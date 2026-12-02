/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.Edges08_08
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

def q11EdgeS005G005082PE : List EV := [q11EdgeS005G005082P00, q11EdgeS005G005082P01, q11EdgeS005G005082P02, q11EdgeS005G005082P03, q11EdgeS005G005082P04, q11EdgeS005G005082P05, q11EdgeS005G005082P06, q11EdgeS005G005082P07, q11EdgeS005G005082P08]
def q11EdgeS005G005082FE : List EV := [q11EdgeS005G005082F00, q11EdgeS005G005082F01, q11EdgeS005G005082F02, q11EdgeS005G005082F03, q11EdgeS005G005082F04]
theorem q11EdgeS005G005082PE_exact : q11PEdges q11EdgeS005G005082X q11EdgeS005G005082Y = q11EdgeS005G005082PE := by
  change [edge (q11EdgeS005G005082X - pinnedEdge 0) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 1) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 2) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 3) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 4) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 5) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 6) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 7) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X - pinnedEdge 8) q11EdgeS005G005082Y] = q11EdgeS005G005082PE
  rw [q11EdgeS005G005082P00_exact, q11EdgeS005G005082P01_exact, q11EdgeS005G005082P02_exact, q11EdgeS005G005082P03_exact, q11EdgeS005G005082P04_exact, q11EdgeS005G005082P05_exact, q11EdgeS005G005082P06_exact, q11EdgeS005G005082P07_exact, q11EdgeS005G005082P08_exact]
  rfl
theorem q11EdgeS005G005082FE_exact : q11FEdges q11EdgeS005G005082X q11EdgeS005G005082Y = q11EdgeS005G005082FE := by
  change [edge (q11EdgeS005G005082X + frequencyEdge 0) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X + frequencyEdge 1) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X + frequencyEdge 2) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X + frequencyEdge 3) q11EdgeS005G005082Y, edge (q11EdgeS005G005082X + frequencyEdge 4) q11EdgeS005G005082Y] = q11EdgeS005G005082FE
  rw [q11EdgeS005G005082F00_exact, q11EdgeS005G005082F01_exact, q11EdgeS005G005082F02_exact, q11EdgeS005G005082F03_exact, q11EdgeS005G005082F04_exact]
  rfl
def q11EdgeS005G005082W : QI := ⟨((-17741291800377618809675569680952814662119516568957 : Rat) / 3499898773473120359546880000000000000000000000000), ((-363696481708314996224887998204251192631495479980889 : Rat) / 71747924856198967370711040000000000000000000000000)⟩
def q11EdgeS005G005082D : QI := ⟨((8427238650105923825374370236245440738565749647 : Rat) / 2938795002109909703504324198400000000000000000), ((2809079556683893709926918734639628942751506821 : Rat) / 979598334036636567834774732800000000000000000)⟩
theorem q11EdgeS005G005082WCore_exact : q11WIcore q11EdgeS005G005082X q11EdgeS005G005082PE q11EdgeS005G005082FE q11EdgeS005G005082E0 q11EdgeS005G005082E2 q11LiteralS005G005082FS48 = q11EdgeS005G005082W := by
  exact q11WICore082_exact q11EdgeS005G005082X q11EdgeS005G005082PE q11EdgeS005G005082FE q11EdgeS005G005082E0 q11EdgeS005G005082E2 q11LiteralS005G005082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G005082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G005082X = (Li2Lean.P0.Q11Data.N3.frac (457792355160111760601) (356375797868763245000)) := by unfold q11EdgeS005G005082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G005082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (274043970121) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (274043970125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G005082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (54682574445) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (27341287223) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G005082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42694754157) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (21347377079) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G005082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (64939800485) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (64939800487) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G005082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23881011281) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (95524045129) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G005082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (66969817915) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (66969817949) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G005082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (43216209337) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (43216209549) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G005082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23006503523) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (23006503529) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G005082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4866740557) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (304171285) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G005082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (762415828891) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (762415828897) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G005082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1788130322637) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1788130322643) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G005082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3154880222933) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3154880222941) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G005082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4790037531629) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1197509382929) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G005082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (207622368385) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (6643915788329) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G005082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (407253420347) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (407253420421) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G005082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-147307751395) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-147307751391) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G005082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-26618715093) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-415917423) (4294967296))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G005082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((274043970121 : Int) * (68719476736) - (304171285) * (1099511627776)) * (1099511627776) = (269177229561) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (274043970121) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (304171285) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (269177229561) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((274043970125 : Int) * (1099511627776) - (4866740557) * (1099511627776)) * (4294967296) = (1051473553) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (274043970125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4866740557) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1051473553) (4294967296)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (269177229561) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1051473553) (4294967296))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((407253420347 : Int) * (1099511627776) - (-147307751391) * (1099511627776)) * (549755813888) = (277280585869) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (407253420347) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-147307751391) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (277280585869) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((407253420421 : Int) * (1099511627776) - (-147307751395) * (1099511627776)) * (137438953472) = (69320146477) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (407253420421) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-147307751395) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (69320146477) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (277280585869) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (69320146477) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((269177229561 : Int) * (549755813888) + (277280585869) * (1099511627776)) * (1099511627776) = (823738401299) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (269177229561) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (277280585869) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (823738401299) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((1051473553 : Int) * (137438953472) + (69320146477) * (4294967296)) * (137438953472) = (102967300173) * (4294967296) * (137438953472) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (1051473553) (4294967296)) + (Li2Lean.P0.Q11Data.N3.frac (69320146477) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (102967300173) (137438953472)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (823738401299) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (102967300173) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((457792355160111760601 : Int) * (1257187716482548928405104471)) * (186843554313018144194560000000000000000000000000) = (575530925606908929029270905619186380807146747071) * (356375797868763245000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (457792355160111760601) (356375797868763245000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (575530925606908929029270905619186380807146747071) (186843554313018144194560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (569644982661640683520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((457792355160111760601 : Int) * (157148464642155793327314923)) * (569644982661640683520000000000000000000000000) = (1754667457032391469604984047331266955744164603) * (356375797868763245000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (457792355160111760601) (356375797868763245000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1754667457032391469604984047331266955744164603) (569644982661640683520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (356375797868763245000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (356375797868763245000) ≤ (457792355160111760601) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (457792355160111760601) (356375797868763245000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (575530925606908929029270905619186380807146747071) (186843554313018144194560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1754667457032391469604984047331266955744164603) (569644982661640683520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((762415828891 : Int) * (1099511627776) - (407253420421) * (1099511627776)) * (549755813888) = (177581204235) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (762415828891) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (407253420421) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (177581204235) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((762415828897 : Int) * (1099511627776) - (407253420347) * (1099511627776)) * (549755813888) = (177581204275) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (762415828897) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (407253420347) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (177581204275) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (177581204235) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (177581204275) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((575530925606908929029270905619186380807146747071 : Int) * (549755813888) + (177581204235) * (186843554313018144194560000000000000000000000000)) * (186843554313018144194560000000000000000000000000) = (635884818262991009428980933862251261178240497071) * (186843554313018144194560000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (575530925606908929029270905619186380807146747071) (186843554313018144194560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (177581204235) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (635884818262991009428980933862251261178240497071) (186843554313018144194560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (569644982661640683520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (569644982661640683520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1754667457032391469604984047331266955744164603 : Int) * (549755813888) + (177581204275) * (569644982661640683520000000000000000000000000)) * (569644982661640683520000000000000000000000000) = (1938673227366771769045103000916891650568383353) * (569644982661640683520000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1754667457032391469604984047331266955744164603) (569644982661640683520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (177581204275) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1938673227366771769045103000916891650568383353) (569644982661640683520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (635884818262991009428980933862251261178240497071) (186843554313018144194560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1938673227366771769045103000916891650568383353) (569644982661640683520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((635884818262991009428980933862251261178240497071 : Int) * (2000000000000000000000) + (1693147180559945309417) * (186843554313018144194560000000000000000000000000)) * (186843554313018144194560000000000000000000000000) = (794061636858433849411094746343730271902326257071) * (186843554313018144194560000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (635884818262991009428980933862251261178240497071) (186843554313018144194560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (794061636858433849411094746343730271902326257071) (186843554313018144194560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (569644982661640683520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (569644982661640683520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((1938673227366771769045103000916891650568383353 : Int) * (1000000000000000000000) + (846573590279972654709) * (569644982661640683520000000000000000000000000)) * (569644982661640683520000000000000000000000000) = (2420919625523609695820125056583463357264063353) * (569644982661640683520000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (1938673227366771769045103000916891650568383353) (569644982661640683520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2420919625523609695820125056583463357264063353) (569644982661640683520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (794061636858433849411094746343730271902326257071) (186843554313018144194560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2420919625523609695820125056583463357264063353) (569644982661640683520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((274043970121 : Int) * (137438953472) - (27341287223) * (1099511627776)) * (1099511627776) = (55313672337) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (274043970121) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (27341287223) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (55313672337) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((274043970125 : Int) * (274877906944) - (54682574445) * (1099511627776)) * (1099511627776) = (55313672345) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (274043970125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (54682574445) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (55313672345) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55313672337) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (55313672345) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (55313672337)) * (34359738368000000000000) = (129065235453) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (55313672337) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (55313672345)) * (20615843020800000000000) = (77439141283) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (55313672345) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((54682574445 : Int) * (137438953472) - (21347377079) * (274877906944)) * (274877906944) = (11987820287) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (54682574445) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (21347377079) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (11987820287) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((27341287223 : Int) * (274877906944) - (42694754157) * (137438953472)) * (274877906944) = (11987820289) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (27341287223) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (42694754157) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (11987820289) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11987820287) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (11987820289) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (11987820287)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11987820287) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (11987820289)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11987820289) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((42694754157 : Int) * (549755813888) - (64939800487) * (274877906944)) * (549755813888) = (20449707827) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (42694754157) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (64939800487) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20449707827) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((21347377079 : Int) * (549755813888) - (64939800485) * (137438953472)) * (549755813888) = (20449707831) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (21347377079) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (64939800485) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20449707831) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20449707827) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (20449707831) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (20449707827)) * (8246337208320000000000) = (88099514161521742231) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (20449707827) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (88099514161521742231) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (20449707831)) * (2748779069440000000000) = (29366504726251389081) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (20449707831) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (29366504726251389081) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (88099514161521742231) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (29366504726251389081) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0325 : ((64939800485 : Int) * (1099511627776) - (95524045129) * (549755813888)) * (1099511627776) = (34355555841) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (64939800485) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (95524045129) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (34355555841) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((64939800487 : Int) * (274877906944) - (23881011281) * (549755813888)) * (549755813888) = (17177777925) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (64939800487) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (23881011281) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (17177777925) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34355555841) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (17177777925) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (34355555841)) * (137438953472000000000000) = (2369836330666423577963) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (34355555841) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2369836330666423577963) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (17177777925)) * (2748779069440000000000) = (47396726625744819631) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (17177777925) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (47396726625744819631) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2369836330666423577963) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (47396726625744819631) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((23881011281 : Int) * (1099511627776) - (66969817949) * (274877906944)) * (1099511627776) = (28554227175) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (23881011281) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (66969817949) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (28554227175) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((95524045129 : Int) * (1099511627776) - (66969817915) * (1099511627776)) * (549755813888) = (14277113607) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (95524045129) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (66969817915) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14277113607) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28554227175) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14277113607) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (28554227175)) * (109951162777600000000) = (1986263960969582273) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (28554227175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1986263960969582273) (109951162777600000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (14277113607)) * (1374389534720000000000) = (24828299546030823353) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (14277113607) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24828299546030823353) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1986263960969582273) (109951162777600000000)), (Li2Lean.P0.Q11Data.N3.frac (24828299546030823353) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((66969817915 : Int) * (1099511627776) - (43216209549) * (1099511627776)) * (549755813888) = (11876804183) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (66969817915) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (43216209549) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11876804183) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((66969817949 : Int) * (1099511627776) - (43216209337) * (1099511627776)) * (274877906944) = (5938402153) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (66969817949) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (43216209337) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5938402153) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11876804183) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (5938402153) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (11876804183)) * (51539607552000000000000) = (955069663518077304173) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11876804183) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (955069663518077304173) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5938402153)) * (25769803776000000000000) = (477534836704542796243) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5938402153) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (477534836704542796243) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (955069663518077304173) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (477534836704542796243) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0480 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((43216209337 : Int) * (1099511627776) - (23006503529) * (1099511627776)) * (68719476736) = (1263106613) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (43216209337) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (23006503529) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1263106613) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((43216209549 : Int) * (1099511627776) - (23006503523) * (1099511627776)) * (549755813888) = (10104853013) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (43216209549) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (23006503523) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10104853013) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1263106613) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (10104853013) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (1263106613)) * (6442450944000000000000) = (118416244967486893387) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1263106613) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (118416244967486893387) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (10104853013)) * (51539607552000000000000) = (947329969958645146987) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10104853013) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (947329969958645146987) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (118416244967486893387) (6442450944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (947329969958645146987) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((23006503523 : Int) * (68719476736) - (304171285) * (1099511627776)) * (1099511627776) = (18139762963) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (23006503523) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (304171285) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (18139762963) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((23006503529 : Int) * (1099511627776) - (4866740557) * (1099511627776)) * (274877906944) = (4534940743) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (23006503529) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4866740557) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4534940743) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18139762963) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4534940743) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (18139762963)) * (103079215104000000000000) = (1700602777763110237037) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18139762963) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1700602777763110237037) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (4534940743)) * (25769803776000000000000) = (425150694651715059257) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4534940743) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (425150694651715059257) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1700602777763110237037) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (425150694651715059257) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((1788130322637 : Int) * (1099511627776) - (762415828897) * (1099511627776)) * (274877906944) = (256428623435) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1788130322637) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (762415828897) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (256428623435) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1788130322643 : Int) * (1099511627776) - (762415828891) * (1099511627776)) * (137438953472) = (128214311719) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1788130322643) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (762415828891) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (128214311719) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (256428623435) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (128214311719) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (256428623435)) * (10307921510400000000000) = (7483056023923947407417) * (187500000000) * (274877906944) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (256428623435) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (7483056023923947407417) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (128214311719)) * (25769803776000000000000) = (18707640060028732229729) * (187500000000) * (137438953472) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (128214311719) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (18707640060028732229729) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7483056023923947407417) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (18707640060028732229729) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((3154880222933 : Int) * (1099511627776) - (1788130322643) * (1099511627776)) * (549755813888) = (683374950145) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (3154880222933) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1788130322643) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (683374950145) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((3154880222941 : Int) * (1099511627776) - (1788130322637) * (1099511627776)) * (68719476736) = (85421868769) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (3154880222941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1788130322637) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (85421868769) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (683374950145) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (85421868769) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (32985348833280000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (683374950145)) * (32985348833280000000000) = (8912284651445527349849) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (683374950145) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (8912284651445527349849) (32985348833280000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (85421868769)) * (20615843020800000000000) = (5570177907210511477789) * (300000000000) * (68719476736) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (85421868769) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (5570177907210511477789) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8912284651445527349849) (32985348833280000000000)), (Li2Lean.P0.Q11Data.N3.frac (5570177907210511477789) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0664 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((4790037531629 : Int) * (1099511627776) - (3154880222941) * (1099511627776)) * (68719476736) = (102197331793) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (4790037531629) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3154880222941) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (102197331793) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1197509382929 : Int) * (1099511627776) - (3154880222933) * (274877906944)) * (1099511627776) = (1635157308783) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1197509382929) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (3154880222933) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1635157308783) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (102197331793) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (1635157308783) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (102197331793)) * (34359738368000000000000) = (227816103885884580077) * (500000000000) * (68719476736) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (102197331793) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (227816103885884580077) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1635157308783)) * (549755813888000000000000) = (3645057662385925247187) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1635157308783) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3645057662385925247187) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (227816103885884580077) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3645057662385925247187) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((207622368385 : Int) * (274877906944) - (1197509382929) * (34359738368)) * (274877906944) = (463469564151) * (34359738368) * (274877906944) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (207622368385) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (1197509382929) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (463469564151) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((6643915788329 : Int) * (1099511627776) - (4790037531629) * (1099511627776)) * (274877906944) = (463469564175) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (6643915788329) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4790037531629) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (463469564175) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (463469564151) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (463469564175) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (463469564151)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (463469564151) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (463469564175)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (463469564175) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (569644982661640683520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (284822491330820341760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((823738401299 : Int) * (569644982661640683520000000000000000000000000) - (2420919625523609695820125056583463357264063353) * (1099511627776)) * (284822491330820341760000000000000000000000000) = (-997074871906366744258475368211060368207226989) * (1099511627776) * (569644982661640683520000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (823738401299) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2420919625523609695820125056583463357264063353) (569644982661640683520000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-997074871906366744258475368211060368207226989) (284822491330820341760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((102967300173 : Int) * (186843554313018144194560000000000000000000000000) - (794061636858433849411094746343730271902326257071) * (137438953472)) * (186843554313018144194560000000000000000000000000) = (-654081115642822129485464019014476121511701257071) * (137438953472) * (186843554313018144194560000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (102967300173) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (794061636858433849411094746343730271902326257071) (186843554313018144194560000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-654081115642822129485464019014476121511701257071) (186843554313018144194560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-997074871906366744258475368211060368207226989) (284822491330820341760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-654081115642822129485464019014476121511701257071) (186843554313018144194560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (34359738368000000000000) + (129065235453) * (1)) * (34359738368000000000000) = (129065235453) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (20615843020800000000000) + (77439141283) * (1)) * (20615843020800000000000) = (77439141283) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((129065235453 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (129065235453) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((77439141283 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (77439141283) * (20615843020800000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((129065235453 : Int) * (8246337208320000000000) + (88099514161521742231) * (34359738368000000000000)) * (206158430208000000000000) = (2202487854812434968493) * (34359738368000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (129065235453) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (88099514161521742231) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2202487854812434968493) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((77439141283 : Int) * (2748779069440000000000) + (29366504726251389081) * (20615843020800000000000)) * (41231686041600000000000) = (440497571048649118781) * (20615843020800000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (77439141283) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (29366504726251389081) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (440497571048649118781) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2202487854812434968493) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (440497571048649118781) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((2202487854812434968493 : Int) * (137438953472000000000000) + (2369836330666423577963) * (206158430208000000000000)) * (3298534883328000000000) = (92115877612993125367) * (206158430208000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (2202487854812434968493) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2369836330666423577963) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (92115877612993125367) (3298534883328000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((440497571048649118781 : Int) * (2748779069440000000000) + (47396726625744819631) * (41231686041600000000000)) * (20615843020800000000000) = (575724235217410706623) * (41231686041600000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (440497571048649118781) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (47396726625744819631) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (575724235217410706623) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (92115877612993125367) (3298534883328000000000)), (Li2Lean.P0.Q11Data.N3.frac (575724235217410706623) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((92115877612993125367 : Int) * (109951162777600000000) + (1986263960969582273) * (3298534883328000000000)) * (3298534883328000000000) = (151703796442080593557) * (3298534883328000000000) * (109951162777600000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (92115877612993125367) (3298534883328000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1986263960969582273) (109951162777600000000)) = (Li2Lean.P0.Q11Data.N3.frac (151703796442080593557) (3298534883328000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((575724235217410706623 : Int) * (1374389534720000000000) + (24828299546030823353) * (20615843020800000000000)) * (10307921510400000000000) = (474074364203936528459) * (20615843020800000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (575724235217410706623) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (24828299546030823353) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (474074364203936528459) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (151703796442080593557) (3298534883328000000000)), (Li2Lean.P0.Q11Data.N3.frac (474074364203936528459) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((151703796442080593557 : Int) * (51539607552000000000000) + (955069663518077304173) * (3298534883328000000000)) * (137438953472000000000000) = (8867843954468230876003) * (3298534883328000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (151703796442080593557) (3298534883328000000000)) + (Li2Lean.P0.Q11Data.N3.frac (955069663518077304173) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8867843954468230876003) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((474074364203936528459 : Int) * (25769803776000000000000) + (477534836704542796243) * (10307921510400000000000)) * (17179869184000000000000) = (1108480498142922744927) * (10307921510400000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (474074364203936528459) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (477534836704542796243) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1108480498142922744927) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8867843954468230876003) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1108480498142922744927) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((8867843954468230876003 : Int) * (6442450944000000000000) + (118416244967486893387) * (137438953472000000000000)) * (412316860416000000000000) = (34182171541323853804777) * (137438953472000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (8867843954468230876003) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (118416244967486893387) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (34182171541323853804777) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((1108480498142922744927 : Int) * (51539607552000000000000) + (947329969958645146987) * (17179869184000000000000)) * (6442450944000000000000) = (534096433048426672721) * (17179869184000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (1108480498142922744927) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (947329969958645146987) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (534096433048426672721) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34182171541323853804777) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (534096433048426672721) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((34182171541323853804777 : Int) * (103079215104000000000000) + (1700602777763110237037) * (412316860416000000000000)) * (5497558138880000000000) = (546461102031683930039) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (34182171541323853804777) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1700602777763110237037) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (546461102031683930039) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((534096433048426672721 : Int) * (25769803776000000000000) + (425150694651715059257) * (6442450944000000000000)) * (25769803776000000000000) = (2561536426845421750141) * (6442450944000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (534096433048426672721) (6442450944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (425150694651715059257) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2561536426845421750141) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (546461102031683930039) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (2561536426845421750141) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (546461102031683930039)) * (2748779069440000000000) = (546461102031683930039) * (1) * (5497558138880000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (546461102031683930039) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (546461102031683930039) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (2561536426845421750141)) * (12884901888000000000000) = (2561536426845421750141) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2561536426845421750141) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2561536426845421750141) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (546461102031683930039) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (2561536426845421750141) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (284822491330820341760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (27342959167758752808960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-997074871906366744258475368211060368207226989 : Int) * (12884901888000000000000) - (2561536426845421750141) * (284822491330820341760000000000000000000000000)) * (27342959167758752808960000000000000000000000000) = (-101155006037894365737563917898894621945794181569) * (284822491330820341760000000000000000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-997074871906366744258475368211060368207226989) (284822491330820341760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2561536426845421750141) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-101155006037894365737563917898894621945794181569) (27342959167758752808960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (186843554313018144194560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (5978993738016580614225920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-654081115642822129485464019014476121511701257071 : Int) * (2748779069440000000000) - (546461102031683930039) * (186843554313018144194560000000000000000000000000)) * (5978993738016580614225920000000000000000000000000) = (-22119227971327052528831862096976630764808766398147) * (186843554313018144194560000000000000000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-654081115642822129485464019014476121511701257071) (186843554313018144194560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (546461102031683930039) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-22119227971327052528831862096976630764808766398147) (5978993738016580614225920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-101155006037894365737563917898894621945794181569) (27342959167758752808960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-22119227971327052528831862096976630764808766398147) (5978993738016580614225920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (10307921510400000000000) + (7483056023923947407417) * (1)) * (10307921510400000000000) = (7483056023923947407417) * (1) * (10307921510400000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (7483056023923947407417) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7483056023923947407417) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (25769803776000000000000) + (18707640060028732229729) * (1)) * (25769803776000000000000) = (18707640060028732229729) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (18707640060028732229729) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18707640060028732229729) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7483056023923947407417) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (18707640060028732229729) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (32985348833280000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((7483056023923947407417 : Int) * (32985348833280000000000) + (8912284651445527349849) * (10307921510400000000000)) * (54975581388800000000000) = (54763439880003598422639) * (10307921510400000000000) * (32985348833280000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (7483056023923947407417) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (8912284651445527349849) (32985348833280000000000)) = (Li2Lean.P0.Q11Data.N3.frac (54763439880003598422639) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((18707640060028732229729 : Int) * (20615843020800000000000) + (5570177907210511477789) * (25769803776000000000000)) * (103079215104000000000000) = (102681449776167486307861) * (25769803776000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (18707640060028732229729) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5570177907210511477789) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (102681449776167486307861) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (54763439880003598422639) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (102681449776167486307861) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((54763439880003598422639 : Int) * (34359738368000000000000) + (227816103885884580077) * (54975581388800000000000)) * (274877906944000000000000) = (275639728231105068753811) * (54975581388800000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (54763439880003598422639) (54975581388800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (227816103885884580077) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (275639728231105068753811) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((102681449776167486307861 : Int) * (549755813888000000000000) + (3645057662385925247187) * (103079215104000000000000)) * (1649267441664000000000000) = (1653838369405837556667337) * (103079215104000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (102681449776167486307861) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3645057662385925247187) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1653838369405837556667337) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (275639728231105068753811) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1653838369405837556667337) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((275639728231105068753811 : Int) * (1) + (0) * (274877906944000000000000)) * (274877906944000000000000) = (275639728231105068753811) * (274877906944000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (275639728231105068753811) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (275639728231105068753811) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((1653838369405837556667337 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1653838369405837556667337) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (1653838369405837556667337) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1653838369405837556667337) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (275639728231105068753811) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1653838369405837556667337) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (27342959167758752808960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (1166632924491040119848960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-101155006037894365737563917898894621945794181569 : Int) * (1649267441664000000000000) - (1653838369405837556667337) * (27342959167758752808960000000000000000000000000)) * (1166632924491040119848960000000000000000000000000) = (-5485813159918853560080092836553167641657026356319) * (27342959167758752808960000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-101155006037894365737563917898894621945794181569) (27342959167758752808960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1653838369405837556667337) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5485813159918853560080092836553167641657026356319) (1166632924491040119848960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (5978993738016580614225920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (23915974952066322456903680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-22119227971327052528831862096976630764808766398147 : Int) * (274877906944000000000000) - (275639728231105068753811) * (5978993738016580614225920000000000000000000000000)) * (23915974952066322456903680000000000000000000000000) = (-112459169715554580676082365716733659406084430826963) * (5978993738016580614225920000000000000000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-22119227971327052528831862096976630764808766398147) (5978993738016580614225920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (275639728231105068753811) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-112459169715554580676082365716733659406084430826963) (23915974952066322456903680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5485813159918853560080092836553167641657026356319) (1166632924491040119848960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-112459169715554580676082365716733659406084430826963) (23915974952066322456903680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (4294967296) - (-415917423) * (51539607552000000000000)) * (51539607552000000000000) = (9453022646425458314171) * (51539607552000000000000) * (4294967296) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-415917423) (4294967296)) = (Li2Lean.P0.Q11Data.N3.frac (9453022646425458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (274877906944) - (-26618715093) * (103079215104000000000000)) * (103079215104000000000000) = (18906045300810469454039) * (103079215104000000000000) * (274877906944) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-26618715093) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (18906045300810469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G005082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9453022646425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (18906045300810469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (9453022646425458314171)) * (25769803776000000000000) = (9453022646425458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9453022646425458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9453022646425458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (18906045300810469454039)) * (51539607552000000000000) = (18906045300810469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (18906045300810469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18906045300810469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G005082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9453022646425458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (18906045300810469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (1166632924491040119848960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (3499898773473120359546880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-5485813159918853560080092836553167641657026356319 : Int) * (51539607552000000000000) - (18906045300810469454039) * (1166632924491040119848960000000000000000000000000)) * (3499898773473120359546880000000000000000000000000) = (-17741291800377618809675569680952814662119516568957) * (1166632924491040119848960000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-5485813159918853560080092836553167641657026356319) (1166632924491040119848960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (18906045300810469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-17741291800377618809675569680952814662119516568957) (3499898773473120359546880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (23915974952066322456903680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (71747924856198967370711040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-112459169715554580676082365716733659406084430826963 : Int) * (25769803776000000000000) - (9453022646425458314171) * (23915974952066322456903680000000000000000000000000)) * (71747924856198967370711040000000000000000000000000) = (-363696481708314996224887998204251192631495479980889) * (23915974952066322456903680000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-112459169715554580676082365716733659406084430826963) (23915974952066322456903680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9453022646425458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-363696481708314996224887998204251192631495479980889) (71747924856198967370711040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G005082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17741291800377618809675569680952814662119516568957) (3499898773473120359546880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-363696481708314996224887998204251192631495479980889) (71747924856198967370711040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G005082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17741291800377618809675569680952814662119516568957) (3499898773473120359546880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-363696481708314996224887998204251192631495479980889) (71747924856198967370711040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G005082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G005082FS48.v))) q11EdgeS005G005082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082E0.g q11EdgeS005G005082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G005082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F00.g q11EdgeS005G005082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P00.g q11EdgeS005G005082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P01.g q11EdgeS005G005082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P02.g q11EdgeS005G005082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P03.g q11EdgeS005G005082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P04.g q11EdgeS005G005082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P05.g q11EdgeS005G005082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P06.g q11EdgeS005G005082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082P07.g q11EdgeS005G005082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F01.g q11EdgeS005G005082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F02.g q11EdgeS005G005082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F03.g q11EdgeS005G005082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G005082F04.g q11EdgeS005G005082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G005082FS48.v))) = q11EdgeS005G005082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G005082DCore_exact : q11DIcore q11EdgeS005G005082Xp q11EdgeS005G005082Yp q11EdgeS005G005082PE q11EdgeS005G005082FE q11EdgeS005G005082E0 q11EdgeS005G005082E2 q11LiteralS005G005082FS48 = q11EdgeS005G005082D := by
  refine q11DICore082_exact q11EdgeS005G005082Xp q11EdgeS005G005082Yp q11EdgeS005G005082PE q11EdgeS005G005082FE q11EdgeS005G005082E0 q11EdgeS005G005082E2 q11LiteralS005G005082FS48 q11EdgeGlobals082L11 q11EdgeS005G005082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G005082Xp = N3.frac (-90425839082760000) (71275159573752649) := by simp only [q11EdgeS005G005082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G005082Yp = N3.frac (1997988457610643379) (14255031914750529800) := by simp only [q11EdgeS005G005082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G005082FS48.c0 = N3.frac (80658263249291367459005771733146821797732638024432379509483764143041133248711765215207872333469090222525364035164718863552532416785347833232177262883283751898889727284389865454251591130332436843895408284385388399996246343180090808027408558156231864270720653747880391805491858965722478060320969011890531130899579899815495360128341868613042095109421907377039780556638813429889718672398146681595509965266845657977628878563270996740478762667488995229983843293535519008659878882453183719345200395804837031758951281057400759189344476429202330537967663066091046339316989267405505057138777012280803196698385663999634979906488787154167477635511002892808560941955181772052884414022039554304468694577877729799174289302626960910677641738728608926646345179321843394082847856187261348949762716549201522765245940904432252801) (87303874591119504693974652433813400121042467830627860421184917488051543170987625518230452655619138677177521516084960870966772928532064656296429574808965609632935224312286741730447707427597634014932620543561237301930712478456834622174275979055525557293626343727952150340240366779496848896182148182739033087360465031316132161613026958037492836968278616619655910044308437048333258140608442229984334532987832979683142846216847025451257856045485627190126988640150225377949209616667162329328329669192727889493702726147442459607590209607327721004668585360332565736239470143481644793137542228851600303465343740669395345263369387491503969669915000404300955823686097215191338437619999313806489617238197455237369121581203438320654592936824993440678996813140104925708043208188498321637738753121998316436925940904432252801) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G005082FS48.c1 = N3.frac (-1659646088327972064517543335653778743342354664499147641922518700355079013150122986346978763267168483653024310610330345781415559593848106371141281209976863634768692833290690114289474038888507430012087443241203844363912126205535991016011099317071180450884669346502666090810147589541535640692917076190634316056895366627598568134972668485577985125833323004509979394631824487165404102231520292259044824582705199372383692783049655860420623364073684094409157643754183493647287241314428234321669100031962810515501191654679856607290045522862604038841293708417340164663004186934533186060612688059151554214805991973259776724708829067267145445151875989345699652272470067150047036949661254038283224408176191264051863484673615479755853688246123989175181680421168879158051494629467250133897808884239705472183035215067394617774931244611419849) (6222597592888931999682897387925678242712656631525422380669780212219856467323505938736342998975946356289443068413835456695177632976551703702568147066162416240707077226355405765013316803510718444999249125729090208311922334585654061304140742744468236564843133920217827789989617843386117581542273046023519145164934344992712528673480977064978959998698492884941002769280784752089116788490858969659356212564877707496306832846584708880031059720070714598349067437279687476378264577897666250120745998141268620412019409438083626697498745571535994148384922901424318133301849408686438339391404214170334074186910528108310770572141162542317345326112236762431001996988946942174095084251730503111444304375157355776850720809890063775669890440036162474178382201814253048058217176505443311150572373400938804375477764138414512633854931244611419849) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G005082FS48.s0 = N3.frac (33409745408038287541478145985512794111384722676442694979862124606815021453836469400260752708663421997144613964705436664705680079656258128022816204338392457960549217862577949057639203045965755645723041294633703261713826002883390952999516899150806037515138084301296063439583682853471979898244135692282214445222829970418199756923740324642022080495873629778320427612653632366039697803480183592024973610896551353923329986087389710660999839668728753427973785316505145442789394112579457689371857650258643642597838441315574359816607408867833296174859310111546218788034313974167008320966156040555820322358621669688235711744256810769532332610808317298974633401865472101242788639236118913383391403491382568380567367447966980518107730515982958745259426794273668604966205497961701018280411915437100226516859098105600000000) (87303874591119504693974652433813400121042467830627860421184917488051543170987625518230452655619138677177521516084960870966772928532064656296429574808965609632935224312286741730447707427597634014932620543561237301930712478456834622174275979055525557293626343727952150340240366779496848896182148182739033087360465031316132161613026958037492836968278616619655910044308437048333258140608442229984334532987832979683142846216847025451257856045485627190126988640150225377949209616667162329328329669192727889493702726147442459607590209607327721004668585360332565736239470143481644793137542228851600303465343740669395345263369387491503969669915000404300955823686097215191338437619999313806489617238197455237369121581203438320654592936824993440678996813140104925708043208188498321637738753121998316436925940904432252801) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G005082FS48.s1 = N3.frac (5997190647672024095892349020574558612184646480510730311815269790608780080792213306200912102233713647321825847545304520691261249453685739097381312228025131624133331988080139322759629269422109807092717069390967358769780737843789906503841775991664365972777086637414556023900794532217072300844983852174336659049679549484679986547446720163960280794656398493540091490069749810955554063572173945720099502190583024215227939812466930830985716501064694060342844131811560993994880600589137482708095200572950472983751854255482403113914054596723690239171155434161423838953185834478353619742301871787602638578340067230074544776586583072223752283313857549054726743752873288973271189769541984923304960562356176235371798987688941390322625476755466043265769131099471636439866802961103254995758968305729060753562987613208535730756141562800000000) (6222597592888931999682897387925678242712656631525422380669780212219856467323505938736342998975946356289443068413835456695177632976551703702568147066162416240707077226355405765013316803510718444999249125729090208311922334585654061304140742744468236564843133920217827789989617843386117581542273046023519145164934344992712528673480977064978959998698492884941002769280784752089116788490858969659356212564877707496306832846584708880031059720070714598349067437279687476378264577897666250120745998141268620412019409438083626697498745571535994148384922901424318133301849408686438339391404214170334074186910528108310770572141162542317345326112236762431001996988946942174095084251730503111444304375157355776850720809890063775669890440036162474178382201814253048058217176505443311150572373400938804375477764138414512633854931244611419849) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G005082FS48.v.lo = N3.frac (-26618715093) (274877906944) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G005082FS48.v.hi = N3.frac (-415917423) (4294967296) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G005082FS48.d.lo = N3.frac (336736991305) (1099511627776) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G005082FS48.d.hi = N3.frac (336736992157) (1099511627776) := by simp only [q11LiteralS005G005082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G005082P00.g.lo = N3.frac (274043970121) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G005082P00.g.hi = N3.frac (274043970125) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G005082P00.l.lo = N3.frac (944914534105) (2199023255552) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G005082P00.l.hi = N3.frac (944914534107) (2199023255552) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G005082P00.a.lo = N3.frac (812028530887) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G005082P00.a.hi = N3.frac (812028530889) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G005082PE.getD 0 dflt).g.lo = q11EdgeS005G005082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G005082PE.getD 0 dflt).g.lo = N3.frac (274043970121) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G005082PE.getD 0 dflt).g.hi = q11EdgeS005G005082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G005082PE.getD 0 dflt).g.hi = N3.frac (274043970125) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G005082PE.getD 0 dflt).l.lo = q11EdgeS005G005082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G005082PE.getD 0 dflt).l.lo = N3.frac (944914534105) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G005082PE.getD 0 dflt).l.hi = q11EdgeS005G005082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G005082PE.getD 0 dflt).l.hi = N3.frac (944914534107) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G005082PE.getD 0 dflt).a.lo = q11EdgeS005G005082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G005082PE.getD 0 dflt).a.lo = N3.frac (812028530887) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G005082PE.getD 0 dflt).a.hi = q11EdgeS005G005082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G005082PE.getD 0 dflt).a.hi = N3.frac (812028530889) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-90425839082760000 : Int) * 1 < (0 : Int) * 71275159573752649 := by decide +kernel
  have hBridge38 : q11EdgeS005G005082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-90425839082760000 : Int) * (944914534107 : Int) * (2448995835091591419586936832 : Int) = (-1335073275126886212745239375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) = N3.frac (-1335073275126886212745239375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-90425839082760000 : Int) * (944914534105 : Int) * (2448995835091591419586936832 : Int) = (-1335073275124060405273903125 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) = N3.frac (-1335073275124060405273903125) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (14255031914750529800 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 14255031914750529800 ≤ (1997988457610643379 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G005082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (1997988457610643379 : Int) * (812028530887 : Int) * (423610090394221218523145830400 : Int) = (43849287350344697764979555329 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo) = N3.frac (43849287350344697764979555329) (423610090394221218523145830400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (1997988457610643379 : Int) * (812028530889 : Int) * (15673573344586185085356395724800 : Int) = (1622423631966749794219464833931 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi) = N3.frac (1622423631966749794219464833931) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-1335073275126886212745239375 : Int) * 423610090394221218523145830400 + (43849287350344697764979555329 : Int) * 2448995835091591419586936832) * (15673573344586185085356395724800 : Int) = (-6922045328849317944265288452827 : Int) * 2448995835091591419586936832 * 423610090394221218523145830400 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) = N3.frac (-6922045328849317944265288452827) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-1335073275124060405273903125 : Int) * 15673573344586185085356395724800 + (1622423631966749794219464833931 : Int) * 2448995835091591419586936832) * (15673573344586185085356395724800 : Int) = (-6922045328827236799533515166069 : Int) * 2448995835091591419586936832 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) = N3.frac (-6922045328827236799533515166069) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G005082P01.g.lo = N3.frac (54682574445) (274877906944) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G005082P01.g.hi = N3.frac (27341287223) (137438953472) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G005082P01.l.lo = N3.frac (412761119487) (1099511627776) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G005082P01.l.hi = N3.frac (1612348123) (4294967296) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G005082P01.a.lo = N3.frac (742160566557) (1099511627776) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G005082P01.a.hi = N3.frac (742160566559) (1099511627776) := by simp only [q11EdgeS005G005082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G005082PE.getD 1 dflt).g.lo = q11EdgeS005G005082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G005082PE.getD 1 dflt).g.lo = N3.frac (54682574445) (274877906944) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G005082PE.getD 1 dflt).g.hi = q11EdgeS005G005082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G005082PE.getD 1 dflt).g.hi = N3.frac (27341287223) (137438953472) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G005082PE.getD 1 dflt).l.lo = q11EdgeS005G005082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G005082PE.getD 1 dflt).l.lo = N3.frac (412761119487) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G005082PE.getD 1 dflt).l.hi = q11EdgeS005G005082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G005082PE.getD 1 dflt).l.hi = N3.frac (1612348123) (4294967296) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G005082PE.getD 1 dflt).a.lo = q11EdgeS005G005082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G005082PE.getD 1 dflt).a.lo = N3.frac (742160566557) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G005082PE.getD 1 dflt).a.hi = q11EdgeS005G005082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G005082PE.getD 1 dflt).a.hi = N3.frac (742160566559) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4783194990413264491380736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-90425839082760000 : Int) * (1612348123 : Int) * (4783194990413264491380736 : Int) = (-2278092686184189494679375 : Int) * 71275159573752649 * 4294967296 := by decide +kernel
  have hBridge95 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) = N3.frac (-2278092686184189494679375) (4783194990413264491380736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-90425839082760000 : Int) * (412761119487 : Int) * (1224497917545795709793468416 : Int) = (-583191727661739606902251875 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) = N3.frac (-583191727661739606902251875) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1997988457610643379 : Int) * (742160566557 : Int) * (15673573344586185085356395724800 : Int) = (1482828245674661668671920876103 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo) = N3.frac (1482828245674661668671920876103) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1997988457610643379 : Int) * (742160566559 : Int) * (15673573344586185085356395724800 : Int) = (1482828245678657645587142162861 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi) = N3.frac (1482828245678657645587142162861) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (4783194990413264491380736 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-2278092686184189494679375 : Int) * 15673573344586185085356395724800 + (1482828245674661668671920876103 : Int) * 4783194990413264491380736) * (15673573344586185085356395724800 : Int) = (-5982025868413690467493455123897 : Int) * 4783194990413264491380736 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) = N3.frac (-5982025868413690467493455123897) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-583191727661739606902251875 : Int) * 15673573344586185085356395724800 + (1482828245678657645587142162861 : Int) * 1224497917545795709793468416) * (15673573344586185085356395724800 : Int) = (-5982025868391609322761681837139 : Int) * 1224497917545795709793468416 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) = N3.frac (-5982025868391609322761681837139) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G005082P02.g.lo = N3.frac (42694754157) (274877906944) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G005082P02.g.hi = N3.frac (21347377079) (137438953472) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G005082P02.l.lo = N3.frac (709735798449) (2199023255552) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G005082P02.l.hi = N3.frac (709735798451) (2199023255552) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G005082P02.a.lo = N3.frac (166098434705) (274877906944) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G005082P02.a.hi = N3.frac (332196869411) (549755813888) := by simp only [q11EdgeS005G005082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G005082PE.getD 2 dflt).g.lo = q11EdgeS005G005082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G005082PE.getD 2 dflt).g.lo = N3.frac (42694754157) (274877906944) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G005082PE.getD 2 dflt).g.hi = q11EdgeS005G005082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G005082PE.getD 2 dflt).g.hi = N3.frac (21347377079) (137438953472) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G005082PE.getD 2 dflt).l.lo = q11EdgeS005G005082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G005082PE.getD 2 dflt).l.lo = N3.frac (709735798449) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G005082PE.getD 2 dflt).l.hi = q11EdgeS005G005082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G005082PE.getD 2 dflt).l.hi = N3.frac (709735798451) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G005082PE.getD 2 dflt).a.lo = q11EdgeS005G005082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G005082PE.getD 2 dflt).a.lo = N3.frac (166098434705) (274877906944) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G005082PE.getD 2 dflt).a.hi = q11EdgeS005G005082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G005082PE.getD 2 dflt).a.hi = N3.frac (332196869411) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-90425839082760000 : Int) * (709735798451 : Int) * (2448995835091591419586936832 : Int) = (-1002788360968817344825074375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) = N3.frac (-1002788360968817344825074375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-90425839082760000 : Int) * (709735798449 : Int) * (2448995835091591419586936832 : Int) = (-1002788360965991537353738125 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) = N3.frac (-1002788360965991537353738125) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1997988457610643379 : Int) * (166098434705 : Int) * (783678667229309254267819786240 : Int) = (66372551073557021919974413639 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge153 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo) = N3.frac (66372551073557021919974413639) (783678667229309254267819786240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (1997988457610643379 : Int) * (332196869411 : Int) * (7836786672293092542678197862400 : Int) = (663725510737568207657354779769 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi) = N3.frac (663725510737568207657354779769) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-1002788360968817344825074375 : Int) * 783678667229309254267819786240 + (66372551073557021919974413639 : Int) * 2448995835091591419586936832) * (783678667229309254267819786240 : Int) = (-254519724436464528424049386361 : Int) * 2448995835091591419586936832 * 783678667229309254267819786240 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) = N3.frac (-254519724436464528424049386361) (783678667229309254267819786240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-1002788360965991537353738125 : Int) * 7836786672293092542678197862400 + (663725510737568207657354779769 : Int) * 2448995835091591419586936832) * (211805045197110609261572915200 : Int) = (-68789114712259586807421816763 : Int) * 2448995835091591419586936832 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) = N3.frac (-68789114712259586807421816763) (211805045197110609261572915200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G005082P03.g.lo = N3.frac (64939800485) (549755813888) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G005082P03.g.hi = N3.frac (64939800487) (549755813888) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G005082P03.l.lo = N3.frac (75048740021) (274877906944) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G005082P03.l.hi = N3.frac (300194960085) (1099511627776) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G005082P03.a.lo = N3.frac (144556772519) (274877906944) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G005082P03.a.hi = N3.frac (289113545039) (549755813888) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G005082PE.getD 3 dflt).g.lo = q11EdgeS005G005082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G005082PE.getD 3 dflt).g.lo = N3.frac (64939800485) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G005082PE.getD 3 dflt).g.hi = q11EdgeS005G005082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G005082PE.getD 3 dflt).g.hi = N3.frac (64939800487) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G005082PE.getD 3 dflt).l.lo = q11EdgeS005G005082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G005082PE.getD 3 dflt).l.lo = N3.frac (75048740021) (274877906944) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G005082PE.getD 3 dflt).l.hi = q11EdgeS005G005082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G005082PE.getD 3 dflt).l.hi = N3.frac (300194960085) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G005082PE.getD 3 dflt).a.lo = q11EdgeS005G005082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G005082PE.getD 3 dflt).a.lo = N3.frac (144556772519) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G005082PE.getD 3 dflt).a.hi = q11EdgeS005G005082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G005082PE.getD 3 dflt).a.hi = N3.frac (289113545039) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-90425839082760000 : Int) * (300194960085 : Int) * (1224497917545795709793468416 : Int) = (-424146580532840175181790625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) = N3.frac (-424146580532840175181790625) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-90425839082760000 : Int) * (75048740021 : Int) * (306124479386448927448367104 : Int) = (-106036645132856817861530625 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge196 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) = N3.frac (-106036645132856817861530625) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (1997988457610643379 : Int) * (144556772519 : Int) * (3918393336146546271339098931200 : Int) = (288822762962409449211336501701 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge201 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo) = N3.frac (288822762962409449211336501701) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (191141138348612013236053606400 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (1997988457610643379 : Int) * (289113545039 : Int) * (191141138348612013236053606400 : Int) = (14088915266507728948299601141 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi) = N3.frac (14088915266507728948299601141) (191141138348612013236053606400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-424146580532840175181790625 : Int) * 3918393336146546271339098931200 + (288822762962409449211336501701 : Int) * 1224497917545795709793468416) * (3918393336146546271339098931200 : Int) = (-1068446294742679111370393498299 : Int) * 1224497917545795709793468416 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) = N3.frac (-1068446294742679111370393498299) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (191141138348612013236053606400 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-106036645132856817861530625 : Int) * 191141138348612013236053606400 + (14088915266507728948299601141 : Int) * 306124479386448927448367104) * (7836786672293092542678197862400 : Int) = (-2136892589474317650374900353219 : Int) * 306124479386448927448367104 * 191141138348612013236053606400 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) = N3.frac (-2136892589474317650374900353219) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G005082P04.g.lo = N3.frac (23881011281) (274877906944) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G005082P04.g.hi = N3.frac (95524045129) (1099511627776) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G005082P04.l.lo = N3.frac (250480571011) (1099511627776) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G005082P04.l.hi = N3.frac (125240285507) (549755813888) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G005082P04.a.lo = N3.frac (241729270893) (549755813888) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G005082P04.a.hi = N3.frac (120864635447) (274877906944) := by simp only [q11EdgeS005G005082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G005082PE.getD 4 dflt).g.lo = q11EdgeS005G005082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G005082PE.getD 4 dflt).g.lo = N3.frac (23881011281) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G005082PE.getD 4 dflt).g.hi = q11EdgeS005G005082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G005082PE.getD 4 dflt).g.hi = N3.frac (95524045129) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G005082PE.getD 4 dflt).l.lo = q11EdgeS005G005082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G005082PE.getD 4 dflt).l.lo = N3.frac (250480571011) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G005082PE.getD 4 dflt).l.hi = q11EdgeS005G005082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G005082PE.getD 4 dflt).l.hi = N3.frac (125240285507) (549755813888) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G005082PE.getD 4 dflt).a.lo = q11EdgeS005G005082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G005082PE.getD 4 dflt).a.lo = N3.frac (241729270893) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G005082PE.getD 4 dflt).a.hi = q11EdgeS005G005082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G005082PE.getD 4 dflt).a.hi = N3.frac (120864635447) (274877906944) := hBridge233.trans hBridge222
  have hInt235 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-90425839082760000 : Int) * (125240285507 : Int) * (612248958772897854896734208 : Int) = (-176952467248982834399364375 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge239 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) = N3.frac (-176952467248982834399364375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-90425839082760000 : Int) * (250480571011 : Int) * (1224497917545795709793468416 : Int) = (-353904934493726957591724375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) = N3.frac (-353904934493726957591724375) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (1997988457610643379 : Int) * (241729270893 : Int) * (7836786672293092542678197862400 : Int) = (482972293110850460882307867447 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge249 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo) = N3.frac (482972293110850460882307867447) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (1997988457610643379 : Int) * (120864635447 : Int) * (3918393336146546271339098931200 : Int) = (241486146556424224669959255413 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge254 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi) = N3.frac (241486146556424224669959255413) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-176952467248982834399364375 : Int) * 7836786672293092542678197862400 + (482972293110850460882307867447 : Int) * 612248958772897854896734208) * (7836786672293092542678197862400 : Int) = (-1782019287676129819429556132553 : Int) * 612248958772897854896734208 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) = N3.frac (-1782019287676129819429556132553) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-353904934493726957591724375 : Int) * 3918393336146546271339098931200 + (241486146556424224669959255413 : Int) * 1224497917545795709793468416) * (3918393336146546271339098931200 : Int) = (-891009643823502039623558744587 : Int) * 1224497917545795709793468416 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) = N3.frac (-891009643823502039623558744587) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G005082P05.g.lo = N3.frac (66969817915) (1099511627776) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G005082P05.g.hi = N3.frac (66969817949) (1099511627776) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G005082P05.l.lo = N3.frac (103860703115) (549755813888) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G005082P05.l.hi = N3.frac (103860703153) (549755813888) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G005082P05.a.lo = N3.frac (95087831083) (274877906944) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G005082P05.a.hi = N3.frac (190175662167) (549755813888) := by simp only [q11EdgeS005G005082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G005082PE.getD 5 dflt).g.lo = q11EdgeS005G005082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G005082PE.getD 5 dflt).g.lo = N3.frac (66969817915) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G005082PE.getD 5 dflt).g.hi = q11EdgeS005G005082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G005082PE.getD 5 dflt).g.hi = N3.frac (66969817949) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G005082PE.getD 5 dflt).l.lo = q11EdgeS005G005082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G005082PE.getD 5 dflt).l.lo = N3.frac (103860703115) (549755813888) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G005082PE.getD 5 dflt).l.hi = q11EdgeS005G005082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G005082PE.getD 5 dflt).l.hi = N3.frac (103860703153) (549755813888) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G005082PE.getD 5 dflt).a.lo = q11EdgeS005G005082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G005082PE.getD 5 dflt).a.lo = N3.frac (95087831083) (274877906944) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G005082PE.getD 5 dflt).a.hi = q11EdgeS005G005082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G005082PE.getD 5 dflt).a.hi = N3.frac (190175662167) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-90425839082760000 : Int) * (103860703153 : Int) * (612248958772897854896734208 : Int) = (-146745175473991908749098125 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge287 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) = N3.frac (-146745175473991908749098125) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-90425839082760000 : Int) * (103860703115 : Int) * (612248958772897854896734208 : Int) = (-146745175420301566793709375 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge292 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) = N3.frac (-146745175420301566793709375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (1997988457610643379 : Int) * (95087831083 : Int) * (3918393336146546271339098931200 : Int) = (189984388963064563405304349457 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge297 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo) = N3.frac (189984388963064563405304349457) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (1997988457610643379 : Int) * (190175662167 : Int) * (7836786672293092542678197862400 : Int) = (379968777928127115268219342293 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge302 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi) = N3.frac (379968777928127115268219342293) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-146745175473991908749098125 : Int) * 3918393336146546271339098931200 + (189984388963064563405304349457 : Int) * 612248958772897854896734208) * (3918393336146546271339098931200 : Int) = (-749184734070483652588923650543 : Int) * 612248958772897854896734208 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) = N3.frac (-749184734070483652588923650543) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-146745175420301566793709375 : Int) * 7836786672293092542678197862400 + (379968777928127115268219342293 : Int) * 612248958772897854896734208) * (211805045197110609261572915200 : Int) = (-40496472093290079451115152911 : Int) * 612248958772897854896734208 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) = N3.frac (-40496472093290079451115152911) (211805045197110609261572915200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G005082P06.g.lo = N3.frac (43216209337) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G005082P06.g.hi = N3.frac (43216209549) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G005082P06.l.lo = N3.frac (174017047925) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G005082P06.l.hi = N3.frac (348034097317) (2199023255552) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G005082P06.a.lo = N3.frac (269794222327) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G005082P06.a.hi = N3.frac (269794222329) (1099511627776) := by simp only [q11EdgeS005G005082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G005082PE.getD 6 dflt).g.lo = q11EdgeS005G005082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G005082PE.getD 6 dflt).g.lo = N3.frac (43216209337) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G005082PE.getD 6 dflt).g.hi = q11EdgeS005G005082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G005082PE.getD 6 dflt).g.hi = N3.frac (43216209549) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G005082PE.getD 6 dflt).l.lo = q11EdgeS005G005082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G005082PE.getD 6 dflt).l.lo = N3.frac (174017047925) (1099511627776) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G005082PE.getD 6 dflt).l.hi = q11EdgeS005G005082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G005082PE.getD 6 dflt).l.hi = N3.frac (348034097317) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G005082PE.getD 6 dflt).a.lo = q11EdgeS005G005082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G005082PE.getD 6 dflt).a.lo = N3.frac (269794222327) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G005082PE.getD 6 dflt).a.hi = q11EdgeS005G005082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G005082PE.getD 6 dflt).a.hi = N3.frac (269794222329) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-90425839082760000 : Int) * (348034097317 : Int) * (2448995835091591419586936832 : Int) = (-491738676239073060264920625 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) = N3.frac (-491738676239073060264920625) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-90425839082760000 : Int) * (174017047925 : Int) * (1224497917545795709793468416 : Int) = (-245869337083171640019890625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge340 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) = N3.frac (-245869337083171640019890625) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (1997988457610643379 : Int) * (269794222327 : Int) * (15673573344586185085356395724800 : Int) = (539045742139385734995436522933 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo) = N3.frac (539045742139385734995436522933) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (1997988457610643379 : Int) * (269794222329 : Int) * (15673573344586185085356395724800 : Int) = (539045742143381711910657809691 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi) = N3.frac (539045742143381711910657809691) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-491738676239073060264920625 : Int) * 15673573344586185085356395724800 + (539045742139385734995436522933 : Int) * 2448995835091591419586936832) * (15673573344586185085356395724800 : Int) = (-2608081785790681850700055477067 : Int) * 2448995835091591419586936832 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) = N3.frac (-2608081785790681850700055477067) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-245869337083171640019890625 : Int) * 15673573344586185085356395724800 + (539045742143381711910657809691 : Int) * 1224497917545795709793468416) * (15673573344586185085356395724800 : Int) = (-2608081772521215280343942190309 : Int) * 1224497917545795709793468416 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) = N3.frac (-2608081772521215280343942190309) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G005082P07.g.lo = N3.frac (23006503523) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G005082P07.g.hi = N3.frac (23006503529) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G005082P07.l.lo = N3.frac (151314135323) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G005082P07.l.hi = N3.frac (151314135337) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G005082P07.a.lo = N3.frac (153396012785) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G005082P07.a.hi = N3.frac (153396012787) (1099511627776) := by simp only [q11EdgeS005G005082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G005082PE.getD 7 dflt).g.lo = q11EdgeS005G005082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G005082PE.getD 7 dflt).g.lo = N3.frac (23006503523) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G005082PE.getD 7 dflt).g.hi = q11EdgeS005G005082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G005082PE.getD 7 dflt).g.hi = N3.frac (23006503529) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G005082PE.getD 7 dflt).l.lo = q11EdgeS005G005082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G005082PE.getD 7 dflt).l.lo = N3.frac (151314135323) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G005082PE.getD 7 dflt).l.hi = q11EdgeS005G005082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G005082PE.getD 7 dflt).l.hi = N3.frac (151314135337) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G005082PE.getD 7 dflt).a.lo = q11EdgeS005G005082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G005082PE.getD 7 dflt).a.lo = N3.frac (153396012785) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G005082PE.getD 7 dflt).a.hi = q11EdgeS005G005082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G005082PE.getD 7 dflt).a.hi = N3.frac (153396012787) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-90425839082760000 : Int) * (151314135337 : Int) * (1224497917545795709793468416 : Int) = (-213792307077039540367033125 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) = N3.frac (-213792307077039540367033125) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-90425839082760000 : Int) * (151314135323 : Int) * (1224497917545795709793468416 : Int) = (-213792307057258888067679375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) = N3.frac (-213792307057258888067679375) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (1997988457610643379 : Int) * (153396012785 : Int) * (3134714668917237017071279144960 : Int) = (61296692597584936463431920103 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo) = N3.frac (61296692597584936463431920103) (3134714668917237017071279144960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (1997988457610643379 : Int) * (153396012787 : Int) * (15673573344586185085356395724800 : Int) = (306483462991920659232380887273 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi) = N3.frac (306483462991920659232380887273) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-213792307077039540367033125 : Int) * 3134714668917237017071279144960 + (61296692597584936463431920103 : Int) * 1224497917545795709793468416) * (3134714668917237017071279144960 : Int) = (-486011613519636286876172879897 : Int) * 1224497917545795709793468416 * 3134714668917237017071279144960 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) = N3.frac (-486011613519636286876172879897) (3134714668917237017071279144960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-213792307057258888067679375 : Int) * 15673573344586185085356395724800 + (306483462991920659232380887273 : Int) * 1224497917545795709793468416) * (15673573344586185085356395724800 : Int) = (-2430058067340993108033915112727 : Int) * 1224497917545795709793468416 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) = N3.frac (-2430058067340993108033915112727) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G005082P08.g.lo = N3.frac (4866740557) (1099511627776) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G005082P08.g.hi = N3.frac (304171285) (68719476736) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G005082P08.l.lo = N3.frac (282175266359) (2199023255552) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G005082P08.l.hi = N3.frac (282175266371) (2199023255552) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G005082P08.a.lo = N3.frac (33445156239) (1099511627776) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G005082P08.a.hi = N3.frac (33445156241) (1099511627776) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G005082PE.getD 8 dflt).g.lo = q11EdgeS005G005082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G005082PE.getD 8 dflt).g.lo = N3.frac (4866740557) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G005082PE.getD 8 dflt).g.hi = q11EdgeS005G005082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G005082PE.getD 8 dflt).g.hi = N3.frac (304171285) (68719476736) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G005082PE.getD 8 dflt).l.lo = q11EdgeS005G005082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G005082PE.getD 8 dflt).l.lo = N3.frac (282175266359) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G005082PE.getD 8 dflt).l.hi = q11EdgeS005G005082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G005082PE.getD 8 dflt).l.hi = N3.frac (282175266371) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G005082PE.getD 8 dflt).a.lo = q11EdgeS005G005082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G005082PE.getD 8 dflt).a.lo = N3.frac (33445156239) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G005082PE.getD 8 dflt).a.hi = q11EdgeS005G005082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G005082PE.getD 8 dflt).a.hi = N3.frac (33445156241) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-90425839082760000 : Int) * (282175266371 : Int) * (2448995835091591419586936832 : Int) = (-398686487968734145529124375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) = N3.frac (-398686487968734145529124375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-90425839082760000 : Int) * (282175266359 : Int) * (2448995835091591419586936832 : Int) = (-398686487951779300701106875 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) = N3.frac (-398686487951779300701106875) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (1997988457610643379 : Int) * (33445156239 : Int) * (15673573344586185085356395724800 : Int) = (66823036128506596439965891581 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo) = N3.frac (66823036128506596439965891581) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (1997988457610643379 : Int) * (33445156241 : Int) * (15673573344586185085356395724800 : Int) = (66823036132502573355187178339 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi) = N3.frac (66823036132502573355187178339) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-398686487968734145529124375 : Int) * 15673573344586185085356395724800 + (66823036128506596439965891581 : Int) * 2448995835091591419586936832) * (15673573344586185085356395724800 : Int) = (-2484770486871391934946430108419 : Int) * 2448995835091591419586936832 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo)) = N3.frac (-2484770486871391934946430108419) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-398686487951779300701106875 : Int) * 15673573344586185085356395724800 + (66823036132502573355187178339 : Int) * 2448995835091591419586936832) * (15673573344586185085356395724800 : Int) = (-2484770486758884951131896821661 : Int) * 2448995835091591419586936832 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi)) = N3.frac (-2484770486758884951131896821661) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G005082F00.g.lo = N3.frac (762415828891) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G005082F00.g.hi = N3.frac (762415828897) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G005082F00.l.lo = N3.frac (411973677153) (549755813888) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G005082F00.l.hi = N3.frac (823947354307) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G005082F00.a.lo = N3.frac (1103655152771) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G005082F00.a.hi = N3.frac (1103655152773) (1099511627776) := by simp only [q11EdgeS005G005082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G005082FE.getD 0 dflt).g.lo = q11EdgeS005G005082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G005082FE.getD 0 dflt).g.lo = N3.frac (762415828891) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G005082FE.getD 0 dflt).g.hi = q11EdgeS005G005082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G005082FE.getD 0 dflt).g.hi = N3.frac (762415828897) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G005082FE.getD 0 dflt).l.lo = q11EdgeS005G005082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G005082FE.getD 0 dflt).l.lo = N3.frac (411973677153) (549755813888) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G005082FE.getD 0 dflt).l.hi = q11EdgeS005G005082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G005082FE.getD 0 dflt).l.hi = N3.frac (823947354307) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G005082FE.getD 0 dflt).a.lo = q11EdgeS005G005082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G005082FE.getD 0 dflt).a.lo = N3.frac (1103655152771) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G005082FE.getD 0 dflt).a.hi = q11EdgeS005G005082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G005082FE.getD 0 dflt).a.hi = N3.frac (1103655152773) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-90425839082760000 : Int) * (823947354307 : Int) * (1224497917545795709793468416 : Int) = (-1164158294894228462741364375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) = N3.frac (-1164158294894228462741364375) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-90425839082760000 : Int) * (411973677153 : Int) * (612248958772897854896734208 : Int) = (-582079147446407779502848125 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge484 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) = N3.frac (-582079147446407779502848125) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (1997988457610643379 : Int) * (1103655152771 : Int) * (15673573344586185085356395724800 : Int) = (2205090256418969276085844653209 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo) = N3.frac (2205090256418969276085844653209) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (1997988457610643379 : Int) * (1103655152773 : Int) * (15673573344586185085356395724800 : Int) = (2205090256422965253001065939967 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi) = N3.frac (2205090256422965253001065939967) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-1164158294894228462741364375 : Int) * 15673573344586185085356395724800 + (2205090256418969276085844653209 : Int) * 1224497917545795709793468416) * (15673573344586185085356395724800 : Int) = (-12696135918227155047003619346791 : Int) * 1224497917545795709793468416 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) = N3.frac (-12696135918227155047003619346791) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-582079147446407779502848125 : Int) * 15673573344586185085356395724800 + (2205090256422965253001065939967 : Int) * 612248958772897854896734208) * (15673573344586185085356395724800 : Int) = (-12696135918205073902271846060033 : Int) * 612248958772897854896734208 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) = N3.frac (-12696135918205073902271846060033) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G005082F01.g.lo = N3.frac (1788130322637) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G005082F01.g.hi = N3.frac (1788130322643) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G005082F01.l.lo = N3.frac (302673563123) (274877906944) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G005082F01.l.hi = N3.frac (1210694252493) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G005082F01.a.lo = N3.frac (1301080521547) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G005082F01.a.hi = N3.frac (1301080521549) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G005082FE.getD 1 dflt).g.lo = q11EdgeS005G005082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G005082FE.getD 1 dflt).g.lo = N3.frac (1788130322637) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G005082FE.getD 1 dflt).g.hi = q11EdgeS005G005082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G005082FE.getD 1 dflt).g.hi = N3.frac (1788130322643) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G005082FE.getD 1 dflt).l.lo = q11EdgeS005G005082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G005082FE.getD 1 dflt).l.lo = N3.frac (302673563123) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G005082FE.getD 1 dflt).l.hi = q11EdgeS005G005082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G005082FE.getD 1 dflt).l.hi = N3.frac (1210694252493) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G005082FE.getD 1 dflt).a.lo = q11EdgeS005G005082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G005082FE.getD 1 dflt).a.lo = N3.frac (1301080521547) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G005082FE.getD 1 dflt).a.hi = q11EdgeS005G005082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G005082FE.getD 1 dflt).a.hi = N3.frac (1301080521549) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-90425839082760000 : Int) * (1210694252493 : Int) * (1224497917545795709793468416 : Int) = (-1710594432099287858801885625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) = N3.frac (-1710594432099287858801885625) (1224497917545795709793468416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-90425839082760000 : Int) * (302673563123 : Int) * (306124479386448927448367104 : Int) = (-427648608024468738766554375 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) = N3.frac (-427648608024468738766554375) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (1997988457610643379 : Int) * (1301080521547 : Int) * (15673573344586185085356395724800 : Int) = (2599543864472941989007542387313 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo) = N3.frac (2599543864472941989007542387313) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (1997988457610643379 : Int) * (1301080521549 : Int) * (15673573344586185085356395724800 : Int) = (2599543864476937965922763674071 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi) = N3.frac (2599543864476937965922763674071) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (1224497917545795709793468416 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-1710594432099287858801885625 : Int) * 15673573344586185085356395724800 + (2599543864472941989007542387313 : Int) * 1224497917545795709793468416) * (423610090394221218523145830400 : Int) = (-521515266659403854152880908451 : Int) * 1224497917545795709793468416 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) = N3.frac (-521515266659403854152880908451) (423610090394221218523145830400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-427648608024468738766554375 : Int) * 15673573344586185085356395724800 + (2599543864476937965922763674071 : Int) * 306124479386448927448367104) * (15673573344586185085356395724800 : Int) = (-19296064866375861458924820325929 : Int) * 306124479386448927448367104 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) = N3.frac (-19296064866375861458924820325929) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G005082F02.g.lo = N3.frac (3154880222933) (1099511627776) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G005082F02.g.hi = N3.frac (3154880222941) (1099511627776) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G005082F02.l.lo = N3.frac (3021671306417) (2199023255552) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G005082F02.l.hi = N3.frac (3021671306419) (2199023255552) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G005082F02.a.lo = N3.frac (351594491281) (274877906944) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G005082F02.a.hi = N3.frac (703188982563) (549755813888) := by simp only [q11EdgeS005G005082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G005082FE.getD 2 dflt).g.lo = q11EdgeS005G005082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G005082FE.getD 2 dflt).g.lo = N3.frac (3154880222933) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G005082FE.getD 2 dflt).g.hi = q11EdgeS005G005082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G005082FE.getD 2 dflt).g.hi = N3.frac (3154880222941) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G005082FE.getD 2 dflt).l.lo = q11EdgeS005G005082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G005082FE.getD 2 dflt).l.lo = N3.frac (3021671306417) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G005082FE.getD 2 dflt).l.hi = q11EdgeS005G005082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G005082FE.getD 2 dflt).l.hi = N3.frac (3021671306419) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G005082FE.getD 2 dflt).a.lo = q11EdgeS005G005082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G005082FE.getD 2 dflt).a.lo = N3.frac (351594491281) (274877906944) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G005082FE.getD 2 dflt).a.hi = q11EdgeS005G005082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G005082FE.getD 2 dflt).a.hi = N3.frac (703188982563) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-90425839082760000 : Int) * (3021671306419 : Int) * (2448995835091591419586936832 : Int) = (-4269330676800588716566194375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) = N3.frac (-4269330676800588716566194375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-90425839082760000 : Int) * (3021671306417 : Int) * (2448995835091591419586936832 : Int) = (-4269330676797762909094858125 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) = N3.frac (-4269330676797762909094858125) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (1997988457610643379 : Int) * (351594491281 : Int) * (3918393336146546271339098931200 : Int) = (702481735338923991610615878499 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo) = N3.frac (702481735338923991610615878499) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (1997988457610643379 : Int) * (703188982563 : Int) * (7836786672293092542678197862400 : Int) = (1404963470679845971678842400377 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi) = N3.frac (1404963470679845971678842400377) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-4269330676800588716566194375 : Int) * 3918393336146546271339098931200 + (702481735338923991610615878499 : Int) * 2448995835091591419586936832) * (3918393336146546271339098931200 : Int) = (-6128447347542017954895295121501 : Int) * 2448995835091591419586936832 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) = N3.frac (-6128447347542017954895295121501) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-4269330676797762909094858125 : Int) * 7836786672293092542678197862400 + (1404963470679845971678842400377 : Int) * 2448995835091591419586936832) * (7836786672293092542678197862400 : Int) = (-12256894695072995337424703599623 : Int) * 2448995835091591419586936832 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) = N3.frac (-12256894695072995337424703599623) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G005082F03.g.lo = N3.frac (4790037531629) (1099511627776) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G005082F03.g.hi = N3.frac (1197509382929) (274877906944) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G005082F03.l.lo = N3.frac (218917793363) (137438953472) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G005082F03.l.hi = N3.frac (3502684693843) (2199023255552) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G005082F03.a.lo = N3.frac (735356817571) (549755813888) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G005082F03.a.hi = N3.frac (183839204393) (137438953472) := by simp only [q11EdgeS005G005082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G005082FE.getD 3 dflt).g.lo = q11EdgeS005G005082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G005082FE.getD 3 dflt).g.lo = N3.frac (4790037531629) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G005082FE.getD 3 dflt).g.hi = q11EdgeS005G005082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G005082FE.getD 3 dflt).g.hi = N3.frac (1197509382929) (274877906944) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G005082FE.getD 3 dflt).l.lo = q11EdgeS005G005082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G005082FE.getD 3 dflt).l.lo = N3.frac (218917793363) (137438953472) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G005082FE.getD 3 dflt).l.hi = q11EdgeS005G005082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G005082FE.getD 3 dflt).l.hi = N3.frac (3502684693843) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G005082FE.getD 3 dflt).a.lo = q11EdgeS005G005082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G005082FE.getD 3 dflt).a.lo = N3.frac (735356817571) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G005082FE.getD 3 dflt).a.hi = q11EdgeS005G005082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G005082FE.getD 3 dflt).a.hi = N3.frac (183839204393) (137438953472) := hBridge617.trans hBridge606
  have hInt619 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-90425839082760000 : Int) * (3502684693843 : Int) * (2448995835091591419586936832 : Int) = (-4948956288798337414678854375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) = N3.frac (-4948956288798337414678854375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-90425839082760000 : Int) * (218917793363 : Int) * (153062239693224463724183552 : Int) = (-309309768046805361495654375 : Int) * 71275159573752649 * 137438953472 := by decide +kernel
  have hBridge628 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) = N3.frac (-309309768046805361495654375) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (1997988457610643379 : Int) * (735356817571 : Int) * (211805045197110609261572915200 : Int) = (39709038749517663508087621957 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo) = N3.frac (39709038749517663508087621957) (211805045197110609261572915200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (1997988457610643379 : Int) * (183839204393 : Int) * (1959196668073273135669549465600 : Int) = (367308608433537884564213163947 : Int) * 14255031914750529800 * 137438953472 := by decide +kernel
  have hBridge638 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi) = N3.frac (367308608433537884564213163947) (1959196668073273135669549465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-4948956288798337414678854375 : Int) * 211805045197110609261572915200 + (39709038749517663508087621957 : Int) * 2448995835091591419586936832) * (7836786672293092542678197862400 : Int) = (-14367425690422526177173091987591 : Int) * 2448995835091591419586936832 * 211805045197110609261572915200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) = N3.frac (-14367425690422526177173091987591) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-309309768046805361495654375 : Int) * 1959196668073273135669549465600 + (367308608433537884564213163947 : Int) * 153062239693224463724183552) * (1959196668073273135669549465600 : Int) = (-3591856422565570742580162836053 : Int) * 153062239693224463724183552 * 1959196668073273135669549465600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) = N3.frac (-3591856422565570742580162836053) (1959196668073273135669549465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G005082F04.g.lo = N3.frac (207622368385) (34359738368) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G005082F04.g.hi = N3.frac (6643915788329) (1099511627776) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G005082F04.l.lo = N3.frac (3901350684289) (2199023255552) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G005082F04.l.hi = N3.frac (3901350684291) (2199023255552) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G005082F04.a.lo = N3.frac (756912095805) (549755813888) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G005082F04.a.hi = N3.frac (378456047903) (274877906944) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G005082FE.getD 4 dflt).g.lo = q11EdgeS005G005082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G005082FE.getD 4 dflt).g.lo = N3.frac (207622368385) (34359738368) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G005082FE.getD 4 dflt).g.hi = q11EdgeS005G005082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G005082FE.getD 4 dflt).g.hi = N3.frac (6643915788329) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G005082FE.getD 4 dflt).l.lo = q11EdgeS005G005082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G005082FE.getD 4 dflt).l.lo = N3.frac (3901350684289) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G005082FE.getD 4 dflt).l.hi = q11EdgeS005G005082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G005082FE.getD 4 dflt).l.hi = N3.frac (3901350684291) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G005082FE.getD 4 dflt).a.lo = q11EdgeS005G005082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G005082FE.getD 4 dflt).a.lo = N3.frac (756912095805) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G005082FE.getD 4 dflt).a.hi = q11EdgeS005G005082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G005082FE.getD 4 dflt).a.hi = N3.frac (378456047903) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-90425839082760000 : Int) * (3901350684291 : Int) * (2448995835091591419586936832 : Int) = (-5512232955986149652826924375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) = N3.frac (-5512232955986149652826924375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-90425839082760000 : Int) * (3901350684289 : Int) * (2448995835091591419586936832 : Int) = (-5512232955983323845355588125 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) = N3.frac (-5512232955983323845355588125) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (1997988457610643379 : Int) * (756912095805 : Int) * (1567357334458618508535639572480 : Int) = (302460326168854296534667385019 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge681 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo) = N3.frac (302460326168854296534667385019) (1567357334458618508535639572480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (1997988457610643379 : Int) * (378456047903 : Int) * (3918393336146546271339098931200 : Int) = (756150815423134735565473784237 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge686 : (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi) = N3.frac (756150815423134735565473784237) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-5512232955986149652826924375 : Int) * 1567357334458618508535639572480 + (302460326168854296534667385019 : Int) * 2448995835091591419586936832) * (1567357334458618508535639572480 : Int) = (-3225368765662281481274564214981 : Int) * 2448995835091591419586936832 * 1567357334458618508535639572480 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) = N3.frac (-3225368765662281481274564214981) (1567357334458618508535639572480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-5512232955983323845355588125 : Int) * 3918393336146546271339098931200 + (756150815423134735565473784237 : Int) * 2448995835091591419586936832) * (3918393336146546271339098931200 : Int) = (-8063421914150183417003467215763 : Int) * 2448995835091591419586936832 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) = N3.frac (-8063421914150183417003467215763) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G005082E0.g.lo = N3.frac (407253420347) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G005082E0.g.hi = N3.frac (407253420421) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G005082E0.l.lo = N3.frac (1186292046165) (2199023255552) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G005082E0.l.hi = N3.frac (1186292046275) (2199023255552) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G005082E0.a.lo = N3.frac (930772168783) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G005082E0.a.hi = N3.frac (930772168785) (1099511627776) := by simp only [q11EdgeS005G005082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-90425839082760000 : Int) * (1186292046275 : Int) * (2448995835091591419586936832 : Int) = (-1676116463775331710542484375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) = N3.frac (-1676116463775331710542484375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-90425839082760000 : Int) * (1186292046165 : Int) * (2448995835091591419586936832 : Int) = (-1676116463619912299618990625 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) = N3.frac (-1676116463619912299618990625) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (1997988457610643379 : Int) * (930772168783 : Int) * (15673573344586185085356395724800 : Int) = (1859672049893659600055809437757 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo) = N3.frac (1859672049893659600055809437757) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (1997988457610643379 : Int) * (930772168785 : Int) * (3134714668917237017071279144960 : Int) = (371934409979531115394206144903 : Int) * 14255031914750529800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi) = N3.frac (371934409979531115394206144903) (3134714668917237017071279144960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-1676116463775331710542484375 : Int) * 15673573344586185085356395724800 + (1859672049893659600055809437757 : Int) * 2448995835091591419586936832) * (15673573344586185085356395724800 : Int) = (-8867473318268463347416090562243 : Int) * 2448995835091591419586936832 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) = N3.frac (-8867473318268463347416090562243) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-1676116463619912299618990625 : Int) * 3134714668917237017071279144960 + (371934409979531115394206144903 : Int) * 2448995835091591419586936832) * (3134714668917237017071279144960 : Int) = (-1773494663453956628118101855097 : Int) * 2448995835091591419586936832 * 3134714668917237017071279144960 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) = N3.frac (-1773494663453956628118101855097) (3134714668917237017071279144960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G005082E2.g.lo = N3.frac (-147307751395) (1099511627776) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G005082E2.g.hi = N3.frac (-147307751391) (1099511627776) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G005082E2.l.lo = N3.frac (648236938147) (2199023255552) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G005082E2.l.hi = N3.frac (648236938149) (2199023255552) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G005082E2.a.lo = N3.frac (-154445654289) (274877906944) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G005082E2.a.hi = N3.frac (-308891308577) (549755813888) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-90425839082760000 : Int) * (648236938149 : Int) * (2448995835091591419586936832 : Int) = (-915896391508789390815800625 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) = N3.frac (-915896391508789390815800625) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-90425839082760000 : Int) * (648236938147 : Int) * (2448995835091591419586936832 : Int) = (-915896391505963583344464375 : Int) * 71275159573752649 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) = N3.frac (-915896391505963583344464375) (2448995835091591419586936832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (1997988457610643379 : Int) * (-154445654289 : Int) * (3918393336146546271339098931200 : Int) = (-308580634597545758279900802531 : Int) * 14255031914750529800 * 274877906944 := by decide +kernel
  have hBridge753 : (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo) = N3.frac (-308580634597545758279900802531) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (1997988457610643379 : Int) * (-308891308577 : Int) * (7836786672293092542678197862400 : Int) = (-617161269193093528102190961683 : Int) * 14255031914750529800 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi) = N3.frac (-617161269193093528102190961683) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-915896391508789390815800625 : Int) * 3918393336146546271339098931200 + (-308580634597545758279900802531 : Int) * 2448995835091591419586936832) * (3918393336146546271339098931200 : Int) = (-1774014861011608783585181802531 : Int) * 2448995835091591419586936832 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)) = N3.frac (-1774014861011608783585181802531) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (2448995835091591419586936832 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-915896391505963583344464375 : Int) * 7836786672293092542678197862400 + (-617161269193093528102190961683 : Int) * 2448995835091591419586936832) * (7836786672293092542678197862400 : Int) = (-3548029722012176994804476961683 : Int) * 2448995835091591419586936832 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)) = N3.frac (-3548029722012176994804476961683) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-6922045328849317944265288452827 : Int) * 15673573344586185085356395724800 - (-5982025868391609322761681837139 : Int) * 15673573344586185085356395724800) * (1959196668073273135669549465600 : Int) = (-117502432557213577687950826961 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))) = N3.frac (-117502432557213577687950826961) (1959196668073273135669549465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-6922045328827236799533515166069 : Int) * 15673573344586185085356395724800 - (-5982025868413690467493455123897 : Int) * 15673573344586185085356395724800) * (3918393336146546271339098931200 : Int) = (-235004865103386583010015010543 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))) = N3.frac (-235004865103386583010015010543) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-117502432557213577687950826961 : Int) * (183674687631869356469020262400000000000000 : Int) = (-822517027900495043815655788727 : Int) * 93750000000 * 1959196668073273135669549465600 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)))) = N3.frac (-822517027900495043815655788727) (183674687631869356469020262400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (122449791754579570979346841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-235004865103386583010015010543 : Int) * (122449791754579570979346841600000000000000 : Int) = (-548344685241235360356701691267 : Int) * 93750000000 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)))) = N3.frac (-548344685241235360356701691267) (122449791754579570979346841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 183674687631869356469020262400000000000000 + (-822517027900495043815655788727 : Int) * 1) * (183674687631869356469020262400000000000000 : Int) = (-822517027900495043815655788727 : Int) * 1 * 183674687631869356469020262400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) = N3.frac (-822517027900495043815655788727) (183674687631869356469020262400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (122449791754579570979346841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (122449791754579570979346841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 122449791754579570979346841600000000000000 + (-548344685241235360356701691267 : Int) * 1) * (122449791754579570979346841600000000000000 : Int) = (-548344685241235360356701691267 : Int) * 1 * 122449791754579570979346841600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) = N3.frac (-548344685241235360356701691267) (122449791754579570979346841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-5982025868413690467493455123897 : Int) * 211805045197110609261572915200 - (-68789114712259586807421816763 : Int) * 15673573344586185085356395724800) * (3134714668917237017071279144960 : Int) = (-178326275941296208748848136687 : Int) * 15673573344586185085356395724800 * 211805045197110609261572915200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))) = N3.frac (-178326275941296208748848136687) (3134714668917237017071279144960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-5982025868391609322761681837139 : Int) * 783678667229309254267819786240 - (-254519724436464528424049386361 : Int) * 15673573344586185085356395724800) * (15673573344586185085356395724800 : Int) = (-891631379662318754280694109919 : Int) * 15673573344586185085356395724800 * 783678667229309254267819786240 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))) = N3.frac (-891631379662318754280694109919) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-178326275941296208748848136687 : Int) * (1 : Int) = (0 : Int) * 1 * 3134714668917237017071279144960 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-891631379662318754280694109919 : Int) * (1 : Int) = (0 : Int) * 1 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-822517027900495043815655788727 : Int) * 1 + (0 : Int) * 183674687631869356469020262400000000000000) * (183674687631869356469020262400000000000000 : Int) = (-822517027900495043815655788727 : Int) * 183674687631869356469020262400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) = N3.frac (-822517027900495043815655788727) (183674687631869356469020262400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (122449791754579570979346841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (122449791754579570979346841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-548344685241235360356701691267 : Int) * 1 + (0 : Int) * 122449791754579570979346841600000000000000) * (122449791754579570979346841600000000000000 : Int) = (-548344685241235360356701691267 : Int) * 122449791754579570979346841600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) = N3.frac (-548344685241235360356701691267) (122449791754579570979346841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-254519724436464528424049386361 : Int) * 7836786672293092542678197862400 - (-2136892589474317650374900353219 : Int) * 783678667229309254267819786240) * (7836786672293092542678197862400 : Int) = (-408304654890327633865593510391 : Int) * 783678667229309254267819786240 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))) = N3.frac (-408304654890327633865593510391) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-68789114712259586807421816763 : Int) * 3918393336146546271339098931200 - (-1068446294742679111370393498299 : Int) * 211805045197110609261572915200) * (7836786672293092542678197862400 : Int) = (-408304654868246489133820223633 : Int) * 211805045197110609261572915200 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))) = N3.frac (-408304654868246489133820223633) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (117551800084396388140172967936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-408304654890327633865593510391 : Int) * (117551800084396388140172967936000000000000 : Int) = (-1759019836862027508675057963671687574923 : Int) * 15000000000 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)))) = N3.frac (-1759019836862027508675057963671687574923) (117551800084396388140172967936000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (117551800084396388140172967936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-408304654868246489133820223633 : Int) * (117551800084396388140172967936000000000000 : Int) = (-1759019836766899590982707459211185677149 : Int) * 15000000000 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)))) = N3.frac (-1759019836766899590982707459211185677149) (117551800084396388140172967936000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (117551800084396388140172967936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-822517027900495043815655788727 : Int) * 117551800084396388140172967936000000000000 + (-1759019836862027508675057963671687574923 : Int) * 183674687631869356469020262400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-43975495934710960163284369792842681992707 : Int) * 183674687631869356469020262400000000000000 * 117551800084396388140172967936000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) = N3.frac (-43975495934710960163284369792842681992707) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (122449791754579570979346841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (117551800084396388140172967936000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-548344685241235360356701691267 : Int) * 117551800084396388140172967936000000000000 + (-1759019836766899590982707459211185677149 : Int) * 122449791754579570979346841600000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-43975495932332762220357335128840482519133 : Int) * 122449791754579570979346841600000000000000 * 117551800084396388140172967936000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) = N3.frac (-43975495932332762220357335128840482519133) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (244899583509159141958693683200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-1068446294742679111370393498299 : Int) * 3918393336146546271339098931200 - (-891009643823502039623558744587 : Int) * 3918393336146546271339098931200) * (244899583509159141958693683200 : Int) = (-11089790682448566984177172107 : Int) * 3918393336146546271339098931200 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))) = N3.frac (-11089790682448566984177172107) (244899583509159141958693683200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-2136892589474317650374900353219 : Int) * 7836786672293092542678197862400 - (-1782019287676129819429556132553 : Int) * 7836786672293092542678197862400) * (3918393336146546271339098931200 : Int) = (-177436650899093915472672110333 : Int) * 7836786672293092542678197862400 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))) = N3.frac (-177436650899093915472672110333) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (244899583509159141958693683200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (30612447938644892744836710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-11089790682448566984177172107 : Int) * (30612447938644892744836710400000000000000 : Int) = (-764970561977891574087302544340419794201 : Int) * 375000000000 * 244899583509159141958693683200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)))) = N3.frac (-764970561977891574087302544340419794201) (30612447938644892744836710400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-177436650899093915472672110333 : Int) * (1469397501054954851752162099200000000000000 : Int) = (-36718586970782804578204648463307017988157 : Int) * 375000000000 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)))) = N3.frac (-36718586970782804578204648463307017988157) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (30612447938644892744836710400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-43975495934710960163284369792842681992707 : Int) * 30612447938644892744836710400000000000000 + (-764970561977891574087302544340419794201 : Int) * 2938795002109909703504324198400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-117412669884588551275665414049522982236003 : Int) * 2938795002109909703504324198400000000000000 * 30612447938644892744836710400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) = N3.frac (-117412669884588551275665414049522982236003) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (979598334036636567834774732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-43975495932332762220357335128840482519133 : Int) * 1469397501054954851752162099200000000000000 + (-36718586970782804578204648463307017988157 : Int) * 2938795002109909703504324198400000000000000) * (979598334036636567834774732800000000000000 : Int) = (-39137556624632790458922210685151506165149 : Int) * 2938795002109909703504324198400000000000000 * 1469397501054954851752162099200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) = N3.frac (-39137556624632790458922210685151506165149) (979598334036636567834774732800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-1782019287676129819429556132553 : Int) * 211805045197110609261572915200 - (-40496472093290079451115152911 : Int) * 7836786672293092542678197862400) * (3918393336146546271339098931200 : Int) = (-141824910112198439869147737423 : Int) * 7836786672293092542678197862400 * 211805045197110609261572915200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))) = N3.frac (-141824910112198439869147737423) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (979598334036636567834774732800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-891009643823502039623558744587 : Int) * 3918393336146546271339098931200 - (-749184734070483652588923650543 : Int) * 3918393336146546271339098931200) * (979598334036636567834774732800 : Int) = (-35456227438254596758658773511 : Int) * 3918393336146546271339098931200 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))) = N3.frac (-35456227438254596758658773511) (979598334036636567834774732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (9795983340366365678347747328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-141824910112198439869147737423 : Int) * (9795983340366365678347747328000000000000 : Int) = (-246637482076776112392649018624884444017 : Int) * 7500000000 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)))) = N3.frac (-246637482076776112392649018624884444017) (9795983340366365678347747328000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (979598334036636567834774732800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (7346987505274774258760810496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-35456227438254596758658773511 : Int) * (7346987505274774258760810496000000000000 : Int) = (-184978111089113972240551277082481841707 : Int) * 7500000000 * 979598334036636567834774732800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)))) = N3.frac (-184978111089113972240551277082481841707) (7346987505274774258760810496000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (9795983340366365678347747328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-117412669884588551275665414049522982236003 : Int) * 9795983340366365678347747328000000000000 + (-246637482076776112392649018624884444017 : Int) * 2938795002109909703504324198400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-191403914507621384993460119636988315441103 : Int) * 2938795002109909703504324198400000000000000 * 9795983340366365678347747328000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) = N3.frac (-191403914507621384993460119636988315441103) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (979598334036636567834774732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (7346987505274774258760810496000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-39137556624632790458922210685151506165149 : Int) * 7346987505274774258760810496000000000000 + (-184978111089113972240551277082481841707 : Int) * 979598334036636567834774732800000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-191403914309543960272987142888447255178247 : Int) * 979598334036636567834774732800000000000000 * 7346987505274774258760810496000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) = N3.frac (-191403914309543960272987142888447255178247) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-749184734070483652588923650543 : Int) * 15673573344586185085356395724800 - (-2608081772521215280343942190309 : Int) * 3918393336146546271339098931200) * (15673573344586185085356395724800 : Int) = (-388657163760719330011752411863 : Int) * 3918393336146546271339098931200 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))) = N3.frac (-388657163760719330011752411863) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (211805045197110609261572915200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-40496472093290079451115152911 : Int) * 15673573344586185085356395724800 - (-2608081785790681850700055477067 : Int) * 211805045197110609261572915200) * (15673573344586185085356395724800 : Int) = (-388657149112784028682465838347 : Int) * 211805045197110609261572915200 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))) = N3.frac (-388657149112784028682465838347) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-388657163760719330011752411863 : Int) * (1469397501054954851752162099200000000000000 : Int) = (-31253749821703234424757360922232528662253 : Int) * 93750000000 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)))) = N3.frac (-31253749821703234424757360922232528662253) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-388657149112784028682465838347 : Int) * (1469397501054954851752162099200000000000000 : Int) = (-31253748643793889122964233563777699409257 : Int) * 93750000000 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)))) = N3.frac (-31253748643793889122964233563777699409257) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-191403914507621384993460119636988315441103 : Int) * 1469397501054954851752162099200000000000000 + (-31253749821703234424757360922232528662253 : Int) * 2938795002109909703504324198400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-253911414151027853842974841481453372765609 : Int) * 2938795002109909703504324198400000000000000 * 1469397501054954851752162099200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) = N3.frac (-253911414151027853842974841481453372765609) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (979598334036636567834774732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-191403914309543960272987142888447255178247 : Int) * 1469397501054954851752162099200000000000000 + (-31253748643793889122964233563777699409257 : Int) * 2938795002109909703504324198400000000000000) * (979598334036636567834774732800000000000000 : Int) = (-84637137199043912839638536672000884665587 : Int) * 2938795002109909703504324198400000000000000 * 1469397501054954851752162099200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) = N3.frac (-84637137199043912839638536672000884665587) (979598334036636567834774732800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-2608081785790681850700055477067 : Int) * 15673573344586185085356395724800 - (-2430058067340993108033915112727 : Int) * 15673573344586185085356395724800) * (783678667229309254267819786240 : Int) = (-8901185922484437133307018217 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))) = N3.frac (-8901185922484437133307018217) (783678667229309254267819786240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-2608081772521215280343942190309 : Int) * 3134714668917237017071279144960 - (-486011613519636286876172879897 : Int) * 15673573344586185085356395724800) * (1959196668073273135669549465600 : Int) = (-22252963115379230745384723853 : Int) * 15673573344586185085356395724800 * 3134714668917237017071279144960 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))) = N3.frac (-22252963115379230745384723853) (1959196668073273135669549465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (24489958350915914195869368320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-8901185922484437133307018217 : Int) * (24489958350915914195869368320000000000000 : Int) = (-278162060074671598441682840236814327261 : Int) * 93750000000 * 783678667229309254267819786240 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)))) = N3.frac (-278162060074671598441682840236814327261) (24489958350915914195869368320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-22252963115379230745384723853 : Int) * (183674687631869356469020262400000000000000 : Int) = (-2086215292044549919264438630473365276147 : Int) * 93750000000 * 1959196668073273135669549465600 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)))) = N3.frac (-2086215292044549919264438630473365276147) (183674687631869356469020262400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (24489958350915914195869368320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-253911414151027853842974841481453372765609 : Int) * 24489958350915914195869368320000000000000 + (-278162060074671598441682840236814327261 : Int) * 2938795002109909703504324198400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-287290861359988445655976782309871092036929 : Int) * 2938795002109909703504324198400000000000000 * 24489958350915914195869368320000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) = N3.frac (-287290861359988445655976782309871092036929) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (979598334036636567834774732800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (183674687631869356469020262400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-84637137199043912839638536672000884665587 : Int) * 183674687631869356469020262400000000000000 + (-2086215292044549919264438630473365276147 : Int) * 979598334036636567834774732800000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-287290856269844537227146628103576498415113 : Int) * 979598334036636567834774732800000000000000 * 183674687631869356469020262400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) = N3.frac (-287290856269844537227146628103576498415113) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (489799167018318283917387366400 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-486011613519636286876172879897 : Int) * 15673573344586185085356395724800 - (-2484770486758884951131896821661 : Int) * 3134714668917237017071279144960) * (489799167018318283917387366400 : Int) = (1709763098771984898469763193 : Int) * 3134714668917237017071279144960 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) = N3.frac (1709763098771984898469763193) (489799167018318283917387366400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-2430058067340993108033915112727 : Int) * 15673573344586185085356395724800 - (-2484770486871391934946430108419 : Int) * 15673573344586185085356395724800) * (3918393336146546271339098931200 : Int) = (13678104882599706728128748923 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) = N3.frac (13678104882599706728128748923) (3918393336146546271339098931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (489799167018318283917387366400 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (15306223969322446372418355200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (1709763098771984898469763193 : Int) * (15306223969322446372418355200000000000000 : Int) = (53430096836054607044256104815093412269 : Int) * 93750000000 * 489799167018318283917387366400 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi)))) = N3.frac (53430096836054607044256104815093412269) (15306223969322446372418355200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (367349375263738712938040524800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (13678104882599706728128748923 : Int) * (367349375263738712938040524800000000000000 : Int) = (1282322332730044400879470504803121251077 : Int) * 93750000000 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo)))) = N3.frac (1282322332730044400879470504803121251077) (367349375263738712938040524800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (15306223969322446372418355200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-287290861359988445655976782309871092036929 : Int) * 15306223969322446372418355200000000000000 + (53430096836054607044256104815093412269 : Int) * 2938795002109909703504324198400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-277032282767465961103479610185373156881281 : Int) * 2938795002109909703504324198400000000000000 * 15306223969322446372418355200000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))))) = N3.frac (-277032282767465961103479610185373156881281) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (367349375263738712938040524800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-287290856269844537227146628103576498415113 : Int) * 367349375263738712938040524800000000000000 + (1282322332730044400879470504803121251077 : Int) * 2938795002109909703504324198400000000000000) * (2938795002109909703504324198400000000000000 : Int) = (-277032277608004182020110864065151528406497 : Int) * 2938795002109909703504324198400000000000000 * 367349375263738712938040524800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))))) = N3.frac (-277032277608004182020110864065151528406497) (2938795002109909703504324198400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-521515266659403854152880908451 : Int) * 15673573344586185085356395724800 - (-12696135918205073902271846060033 : Int) * 423610090394221218523145830400) * (7836786672293092542678197862400 : Int) = (-3299964474096434350692373776327 : Int) * 423610090394221218523145830400 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))) = N3.frac (-3299964474096434350692373776327) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-19296064866375861458924820325929 : Int) * 15673573344586185085356395724800 - (-12696135918227155047003619346791 : Int) * 15673573344586185085356395724800) * (7836786672293092542678197862400 : Int) = (-3299964474074353205960600489569 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))) = N3.frac (-3299964474074353205960600489569) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (489799167018318283917387366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-3299964474096434350692373776327 : Int) * (489799167018318283917387366400000000000000 : Int) = (-160498327018744970728754077886697528618219 : Int) * 187500000000 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)))) = N3.frac (-160498327018744970728754077886697528618219) (489799167018318283917387366400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-3299964474074353205960600489569 : Int) * (1469397501054954851752162099200000000000000 : Int) = (-481494981053013071330767477231426747909079 : Int) * 187500000000 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)))) = N3.frac (-481494981053013071330767477231426747909079) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (489799167018318283917387366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (489799167018318283917387366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 489799167018318283917387366400000000000000 + (-160498327018744970728754077886697528618219 : Int) * 1) * (489799167018318283917387366400000000000000 : Int) = (-160498327018744970728754077886697528618219 : Int) * 1 * 489799167018318283917387366400000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) = N3.frac (-160498327018744970728754077886697528618219) (489799167018318283917387366400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 1469397501054954851752162099200000000000000 + (-481494981053013071330767477231426747909079 : Int) * 1) * (1469397501054954851752162099200000000000000 : Int) = (-481494981053013071330767477231426747909079 : Int) * 1 * 1469397501054954851752162099200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) = N3.frac (-481494981053013071330767477231426747909079) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (626942933783447403414255828992 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-6128447347542017954895295121501 : Int) * 15673573344586185085356395724800 - (-19296064866375861458924820325929 : Int) * 3918393336146546271339098931200) * (626942933783447403414255828992 : Int) = (-208708980951688414426254406403 : Int) * 3918393336146546271339098931200 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))) = N3.frac (-208708980951688414426254406403) (626942933783447403414255828992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-12256894695072995337424703599623 : Int) * 423610090394221218523145830400 - (-521515266659403854152880908451 : Int) * 7836786672293092542678197862400) * (15673573344586185085356395724800 : Int) = (-5217724523748048071192813586559 : Int) * 7836786672293092542678197862400 * 423610090394221218523145830400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))) = N3.frac (-5217724523748048071192813586559) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (626942933783447403414255828992 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (188082880135034221024276748697600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-208708980951688414426254406403 : Int) * (188082880135034221024276748697600000000000 : Int) = (-13609467592863149486279047422544582521143 : Int) * 300000000000 * 626942933783447403414255828992 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)))) = N3.frac (-13609467592863149486279047422544582521143) (188082880135034221024276748697600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (4702072003375855525606918717440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-5217724523748048071192813586559 : Int) * (4702072003375855525606918717440000000000000 : Int) = (-340236689818699008433563449071156953443779 : Int) * 300000000000 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)))) = N3.frac (-340236689818699008433563449071156953443779) (4702072003375855525606918717440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (489799167018318283917387366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (188082880135034221024276748697600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-160498327018744970728754077886697528618219 : Int) * 188082880135034221024276748697600000000000 + (-13609467592863149486279047422544582521143 : Int) * 489799167018318283917387366400000000000000) * (23510360016879277628034593587200000000000000 : Int) = (-9405103146007652280765076666379554188817387 : Int) * 489799167018318283917387366400000000000000 * 188082880135034221024276748697600000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))))) = N3.frac (-9405103146007652280765076666379554188817387) (23510360016879277628034593587200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (4702072003375855525606918717440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (635415135591331827784718745600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-481494981053013071330767477231426747909079 : Int) * 4702072003375855525606918717440000000000000 + (-340236689818699008433563449071156953443779 : Int) * 1469397501054954851752162099200000000000000) * (635415135591331827784718745600000000000000 : Int) = (-254191976917343356309732348136719263074707 : Int) * 1469397501054954851752162099200000000000000 * 4702072003375855525606918717440000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))))) = N3.frac (-254191976917343356309732348136719263074707) (635415135591331827784718745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (1654726915602426634856038400 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-14367425690422526177173091987591 : Int) * 7836786672293092542678197862400 - (-12256894695072995337424703599623 : Int) * 7836786672293092542678197862400) * (1654726915602426634856038400 : Int) = (-445635767599140802311737413 : Int) * 7836786672293092542678197862400 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi))) = N3.frac (-445635767599140802311737413) (1654726915602426634856038400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-3591856422565570742580162836053 : Int) * 3918393336146546271339098931200 - (-6128447347542017954895295121501 : Int) * 1959196668073273135669549465600) * (783678667229309254267819786240 : Int) = (-211053099517824706053006110121 : Int) * 1959196668073273135669549465600 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo))) = N3.frac (-211053099517824706053006110121) (783678667229309254267819786240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (1654726915602426634856038400 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (827363457801213317428019200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-445635767599140802311737413 : Int) * (827363457801213317428019200000000000000 : Int) = (-993401711624584611309606744449850257 : Int) * 500000000000 * 1654726915602426634856038400 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)))) = N3.frac (-993401711624584611309606744449850257) (827363457801213317428019200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (783678667229309254267819786240 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (391839333614654627133909893120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-211053099517824706053006110121 : Int) * (391839333614654627133909893120000000000000 : Int) = (-470475050587221058588579919767909399269 : Int) * 500000000000 * 783678667229309254267819786240 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)))) = N3.frac (-470475050587221058588579919767909399269) (391839333614654627133909893120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (827363457801213317428019200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-9405103146007652280765076666379554188817387 : Int) * 827363457801213317428019200000000000000 + (-993401711624584611309606744449850257 : Int) * 23510360016879277628034593587200000000000000) * (23510360016879277628034593587200000000000000 : Int) = (-9433331649045176477080050451629841133720299 : Int) * 23510360016879277628034593587200000000000000 * 827363457801213317428019200000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi))))) = N3.frac (-9433331649045176477080050451629841133720299) (23510360016879277628034593587200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (635415135591331827784718745600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (391839333614654627133909893120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-254191976917343356309732348136719263074707 : Int) * 391839333614654627133909893120000000000000 + (-470475050587221058588579919767909399269 : Int) * 635415135591331827784718745600000000000000) * (23510360016879277628034593587200000000000000 : Int) = (-9433331648976937446975411676244687297720299 : Int) * 635415135591331827784718745600000000000000 * 391839333614654627133909893120000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo))))) = N3.frac (-9433331648976937446975411676244687297720299) (23510360016879277628034593587200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (1959196668073273135669549465600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-3225368765662281481274564214981 : Int) * 1959196668073273135669549465600 - (-3591856422565570742580162836053 : Int) * 1567357334458618508535639572480) * (7836786672293092542678197862400 : Int) = (-1759418138049124436052169730693 : Int) * 1567357334458618508535639572480 * 1959196668073273135669549465600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi))) = N3.frac (-1759418138049124436052169730693) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-8063421914150183417003467215763 : Int) * 7836786672293092542678197862400 - (-14367425690422526177173091987591 : Int) * 3918393336146546271339098931200) * (1567357334458618508535639572480 : Int) = (-351883627575568131366768488787 : Int) * 3918393336146546271339098931200 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo))) = N3.frac (-351883627575568131366768488787) (1567357334458618508535639572480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1759418138049124436052169730693 : Int) * (1 : Int) = (0 : Int) * 1 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-351883627575568131366768488787 : Int) * (1 : Int) = (0 : Int) * 1 * 1567357334458618508535639572480 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-9433331649045176477080050451629841133720299 : Int) * 1 + (0 : Int) * 23510360016879277628034593587200000000000000) * (23510360016879277628034593587200000000000000 : Int) = (-9433331649045176477080050451629841133720299 : Int) * 23510360016879277628034593587200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi))))) = N3.frac (-9433331649045176477080050451629841133720299) (23510360016879277628034593587200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-9433331648976937446975411676244687297720299 : Int) * 1 + (0 : Int) * 23510360016879277628034593587200000000000000) * (23510360016879277628034593587200000000000000 : Int) = (-9433331648976937446975411676244687297720299 : Int) * 23510360016879277628034593587200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo))))) = N3.frac (-9433331648976937446975411676244687297720299) (23510360016879277628034593587200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-6922045328849317944265288452827 : Int) * 15673573344586185085356395724800 - (-2484770486758884951131896821661 : Int) * 15673573344586185085356395724800) * (7836786672293092542678197862400 : Int) = (-2218637421045216496566695815583 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) = N3.frac (-2218637421045216496566695815583) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (313471466891723701707127914496 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-6922045328827236799533515166069 : Int) * 15673573344586185085356395724800 - (-2484770486871391934946430108419 : Int) * 15673573344586185085356395724800) * (313471466891723701707127914496 : Int) = (-88745496839116897291741701153 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) = N3.frac (-88745496839116897291741701153) (313471466891723701707127914496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-8867473318268463347416090562243 : Int) * 7836786672293092542678197862400 - (-3548029722012176994804476961683 : Int) * 15673573344586185085356395724800) * (15673573344586185085356395724800 : Int) = (-1771413874244109357807136638877 : Int) * 15673573344586185085356395724800 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi))) = N3.frac (-1771413874244109357807136638877) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (3918393336146546271339098931200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-1773494663453956628118101855097 : Int) * 3918393336146546271339098931200 - (-1774014861011608783585181802531 : Int) * 3134714668917237017071279144960) * (15673573344586185085356395724800 : Int) = (-1771413873223348006249782065361 : Int) * 3134714668917237017071279144960 * 3918393336146546271339098931200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo))) = N3.frac (-1771413873223348006249782065361) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-2218637421045216496566695815583 : Int) * 15673573344586185085356395724800 + (-1771413874244109357807136638877 : Int) * 7836786672293092542678197862400) * (423610090394221218523145830400 : Int) = (-167802397738771414890284547839 : Int) * 7836786672293092542678197862400 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)))) = N3.frac (-167802397738771414890284547839) (423610090394221218523145830400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (313471466891723701707127914496 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-88745496839116897291741701153 : Int) * 15673573344586185085356395724800 + (-1771413873223348006249782065361 : Int) * 313471466891723701707127914496) * (15673573344586185085356395724800 : Int) = (-6208688715179192870836867123011 : Int) * 313471466891723701707127914496 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)))) = N3.frac (-6208688715179192870836867123011) (15673573344586185085356395724800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2848224913308203417600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-90425839082760000 : Int) * (157148464642155793327314923 : Int) * (2848224913308203417600000000000000000 : Int) = (-8664805960874621532998699381258524407 : Int) * 71275159573752649 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-8664805960874621532998699381258524407) (2848224913308203417600000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (934217771565090720972800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-90425839082760000 : Int) * (1257187716482548928405104471 : Int) * (934217771565090720972800000000000000000 : Int) = (-2842056353686836778141956324690815375499 : Int) * 71275159573752649 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-2842056353686836778141956324690815375499) (934217771565090720972800000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (3134714668917237017071279144960 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-12696135918227155047003619346791 : Int) * 3134714668917237017071279144960 - (-1773494663453956628118101855097 : Int) * 15673573344586185085356395724800) * (7836786672293092542678197862400 : Int) = (-1914331300478685953206555035653 : Int) * 15673573344586185085356395724800 * 3134714668917237017071279144960 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi))) = N3.frac (-1914331300478685953206555035653) (7836786672293092542678197862400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-12696135918205073902271846060033 : Int) * 15673573344586185085356395724800 - (-8867473318268463347416090562243 : Int) * 15673573344586185085356395724800) * (1567357334458618508535639572480 : Int) = (-382866259993661055485575549779 : Int) * 15673573344586185085356395724800 * 15673573344586185085356395724800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo))) = N3.frac (-382866259993661055485575549779) (1567357334458618508535639572480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2848224913308203417600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (7836786672293092542678197862400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-8664805960874621532998699381258524407 : Int) * 7836786672293092542678197862400 + (-1914331300478685953206555035653 : Int) * 2848224913308203417600000000000000000) * (239159749520663224569036800000000000000000 : Int) = (-785987181942211369357155927208168365297601 : Int) * 2848224913308203417600000000000000000 * 7836786672293092542678197862400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) = N3.frac (-785987181942211369357155927208168365297601) (239159749520663224569036800000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (934217771565090720972800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (1567357334458618508535639572480 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-2842056353686836778141956324690815375499 : Int) * 1567357334458618508535639572480 + (-382866259993661055485575549779 : Int) * 934217771565090720972800000000000000000) * (239159749520663224569036800000000000000000 : Int) = (-785987181547745781532095877375701031049619 : Int) * 934217771565090720972800000000000000000 * 1567357334458618508535639572480 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) = N3.frac (-785987181547745781532095877375701031049619) (239159749520663224569036800000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-785987181942211369357155927208168365297601 : Int) * 1 + (0 : Int) * 239159749520663224569036800000000000000000) * (239159749520663224569036800000000000000000 : Int) = (-785987181942211369357155927208168365297601 : Int) * 239159749520663224569036800000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) + (0 : Rat)) = N3.frac (-785987181942211369357155927208168365297601) (239159749520663224569036800000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-785987181547745781532095877375701031049619 : Int) * 1 + (0 : Int) * 239159749520663224569036800000000000000000) * (239159749520663224569036800000000000000000 : Int) = (-785987181547745781532095877375701031049619 : Int) * 239159749520663224569036800000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) + (0 : Rat)) = N3.frac (-785987181547745781532095877375701031049619) (239159749520663224569036800000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (423610090394221218523145830400 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (478319499041326449138073600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-167802397738771414890284547839 : Int) * 239159749520663224569036800000000000000000 - (-785987181547745781532095877375701031049619 : Int) * 423610090394221218523145830400) * (478319499041326449138073600000000000000000 : Int) = (1382500220140946203233243016041593712489863 : Int) * 423610090394221218523145830400 * 239159749520663224569036800000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) + (0 : Rat))) = N3.frac (1382500220140946203233243016041593712489863) (478319499041326449138073600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (15673573344586185085356395724800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (239159749520663224569036800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (478319499041326449138073600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-6208688715179192870836867123011 : Int) * 239159749520663224569036800000000000000000 - (-785987181942211369357155927208168365297601 : Int) * 15673573344586185085356395724800) * (478319499041326449138073600000000000000000 : Int) = (1382500220965135846904104727859604552860827 : Int) * 15673573344586185085356395724800 * 239159749520663224569036800000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) + (0 : Rat))) = N3.frac (1382500220965135846904104727859604552860827) (478319499041326449138073600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-277032282767465961103479610185373156881281 : Int) * (1469397501054954851752162099200000000000000 : Int) = (-277032282767465961103479610185373156881281 : Int) * 1 * 2938795002109909703504324198400000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi)))))) = N3.frac (-277032282767465961103479610185373156881281) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (2938795002109909703504324198400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-277032277608004182020110864065151528406497 : Int) * (1469397501054954851752162099200000000000000 : Int) = (-277032277608004182020110864065151528406497 : Int) * 1 * 2938795002109909703504324198400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo)))))) = N3.frac (-277032277608004182020110864065151528406497) (1469397501054954851752162099200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (478319499041326449138073600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (183674687631869356469020262400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((1382500220140946203233243016041593712489863 : Int) * 1469397501054954851752162099200000000000000 - (-277032277608004182020110864065151528406497 : Int) * 478319499041326449138073600000000000000000) * (183674687631869356469020262400000000000000000 : Int) = (565509119235123864794079176168115926646919517 : Int) * 478319499041326449138073600000000000000000 * 1469397501054954851752162099200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))))))) = N3.frac (565509119235123864794079176168115926646919517) (183674687631869356469020262400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (478319499041326449138073600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (1469397501054954851752162099200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (183674687631869356469020262400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1382500220965135846904104727859604552860827 : Int) * 1469397501054954851752162099200000000000000 - (-277032282767465961103479610185373156881281 : Int) * 478319499041326449138073600000000000000000) * (183674687631869356469020262400000000000000000 : Int) = (565509120196545410349111166771259792908717693 : Int) * 478319499041326449138073600000000000000000 * 1469397501054954851752162099200000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))))))) = N3.frac (565509120196545410349111166771259792908717693) (183674687631869356469020262400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (183674687631869356469020262400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (2938795002109909703504324198400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((565509119235123864794079176168115926646919517 : Int) * 23510360016879277628034593587200000000000000 - (-9433331648976937446975411676244687297720299 : Int) * 183674687631869356469020262400000000000000000) * (2938795002109909703504324198400000000000000000 : Int) = (10227312363884099017577193278220440738565749647 : Int) * 183674687631869356469020262400000000000000000 * 23510360016879277628034593587200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)))))) = N3.frac (10227312363884099017577193278220440738565749647) (2938795002109909703504324198400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (183674687631869356469020262400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (23510360016879277628034593587200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (979598334036636567834774732800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((565509120196545410349111166771259792908717693 : Int) * 23510360016879277628034593587200000000000000 - (-9433331649045176477080050451629841133720299 : Int) * 183674687631869356469020262400000000000000000) * (979598334036636567834774732800000000000000000 : Int) = (3409104126425124541740261658264628942751506821 : Int) * 183674687631869356469020262400000000000000000 * 23510360016879277628034593587200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)))))) = N3.frac (3409104126425124541740261658264628942751506821) (979598334036636567834774732800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (336736991305 : Int) * (549755813888 : Int) = (336736991305 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G005082FS48.d.lo) = N3.frac (336736991305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (336736992157 : Int) * (549755813888 : Int) = (336736992157 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G005082FS48.d.hi) = N3.frac (336736992157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (2938795002109909703504324198400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (2938795002109909703504324198400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((10227312363884099017577193278220440738565749647 : Int) * 549755813888 - (336736992157 : Int) * 2938795002109909703504324198400000000000000000) * (2938795002109909703504324198400000000000000000 : Int) = (8427238650105923825374370236245440738565749647 : Int) * 2938795002109909703504324198400000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G005082FS48.d.hi)) = N3.frac (8427238650105923825374370236245440738565749647) (2938795002109909703504324198400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (979598334036636567834774732800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (979598334036636567834774732800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((3409104126425124541740261658264628942751506821 : Int) * 549755813888 - (336736991305 : Int) * 979598334036636567834774732800000000000000000) * (979598334036636567834774732800000000000000000 : Int) = (2809079556683893709926918734639628942751506821 : Int) * 979598334036636567834774732800000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G005082FS48.d.lo)) = N3.frac (2809079556683893709926918734639628942751506821) (979598334036636567834774732800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G005082D.lo = N3.frac (8427238650105923825374370236245440738565749647) (2938795002109909703504324198400000000000000000) := by simp only [q11EdgeS005G005082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G005082D.hi = N3.frac (2809079556683893709926918734639628942751506821) (979598334036636567834774732800000000000000000) := by simp only [q11EdgeS005G005082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (2938795002109909703504324198400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (2938795002109909703504324198400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (8427238650105923825374370236245440738565749647 : Int) * 2938795002109909703504324198400000000000000000 = (8427238650105923825374370236245440738565749647 : Int) * 2938795002109909703504324198400000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.hi)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G005082FS48.d.hi)) = q11EdgeS005G005082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (979598334036636567834774732800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (979598334036636567834774732800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (2809079556683893709926918734639628942751506821 : Int) * 979598334036636567834774732800000000000000000 = (2809079556683893709926918734639628942751506821 : Int) * 979598334036636567834774732800000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E2.l.hi) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E2.a.lo)))) - (((q11EdgeS005G005082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * q11EdgeS005G005082E0.l.lo) + (q11EdgeS005G005082Yp * q11EdgeS005G005082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 0 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 5 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 6 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 7 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082PE.getD 8 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 0 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 1 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 2 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 4 dflt).l.hi) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G005082Xp * (q11EdgeS005G005082FE.getD 3 dflt).l.lo) + (q11EdgeS005G005082Yp * (q11EdgeS005G005082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G005082FS48.d.lo)) = q11EdgeS005G005082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G005082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G005082C q11LiteralS005G005082S = q11EdgeS005G005082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G005082C q11LiteralS005G005082S q11EdgeS005G005082X q11EdgeS005G005082Y q11EdgeS005G005082PE q11EdgeS005G005082FE q11EdgeS005G005082E0 q11EdgeS005G005082E2 q11LiteralS005G005082FS48 q11EdgeS005G005082W
    q11EdgeS005G005082X_exact q11EdgeS005G005082Y_exact q11EdgeS005G005082PE_exact q11EdgeS005G005082FE_exact q11EdgeS005G005082E0_exact q11EdgeS005G005082E2_exact q11LiteralS005G005082FS48_exact q11EdgeS005G005082WCore_exact
theorem q11EdgeS005G005082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G005082C q11LiteralS005G005082S = (q11EdgeS005G005082W, q11EdgeS005G005082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G005082C q11LiteralS005G005082S q11EdgeS005G005082X q11EdgeS005G005082Y q11EdgeS005G005082Xp q11EdgeS005G005082Yp q11EdgeS005G005082PE q11EdgeS005G005082FE q11EdgeS005G005082E0 q11EdgeS005G005082E2 q11LiteralS005G005082FS48 q11EdgeS005G005082W q11EdgeS005G005082D
    q11EdgeS005G005082X_exact q11EdgeS005G005082Y_exact q11EdgeS005G005082Xp_exact q11EdgeS005G005082Yp_exact q11EdgeS005G005082PE_exact q11EdgeS005G005082FE_exact q11EdgeS005G005082E0_exact q11EdgeS005G005082E2_exact q11LiteralS005G005082FS48_exact q11EdgeS005G005082WCore_exact q11EdgeS005G005082DCore_exact
def q11EdgeS005G005082TAtanMagnitude : Rat := ((176847843 : Rat) / 200000000)
def q11EdgeS005G005082TAtanReduced : Rat := ((176847843 : Rat) / 200000000)
def q11EdgeS005G005082TAtanRatio : Rat := ((107391372 : Rat) / 1330543529)
def q11EdgeS005G005082TAtanDown : Rat := ((88744230957 : Rat) / 1099511627776)
def q11EdgeS005G005082TAtanUp : Rat := ((44372115479 : Rat) / 549755813888)
def q11EdgeS005G005082TAtanIndex : Nat := 3
theorem q11EdgeS005G005082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G005082T = q11EdgeS005G005082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G005082T = N3.frac (176847843) (200000000) := by simp only [q11LiteralS005G005082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (200000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 200000000 ≤ (176847843 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G005082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082TAtanMagnitude = N3.frac (176847843) (200000000) := by simp only [q11EdgeS005G005082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (176847843 : Int) * 200000000 = (176847843 : Int) * 200000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G005082T = q11EdgeS005G005082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G005082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082TAtanMagnitude = q11EdgeS005G005082TAtanReduced := by
  have hBridge1 : q11EdgeS005G005082TAtanMagnitude = N3.frac (176847843) (200000000) := by simp only [q11EdgeS005G005082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G005082TAtanReduced = N3.frac (176847843) (200000000) := by simp only [q11EdgeS005G005082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (200000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (176847843 : Int) * 1 ≤ (1 : Int) * 200000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G005082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G005082TAtanMagnitude) = q11EdgeS005G005082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G005082TAtanMagnitude) = N3.frac (176847843) (200000000) := hBridge8.trans hBridge1
  have hInt10 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (176847843 : Int) * 200000000 = (176847843 : Int) * 200000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G005082TAtanMagnitude) = q11EdgeS005G005082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G005082TAtanIndex_exact : atIdx q11EdgeS005G005082TAtanReduced = q11EdgeS005G005082TAtanIndex := by
  have hBridge1 : q11EdgeS005G005082TAtanReduced = N3.frac (176847843) (200000000) := by simp only [q11EdgeS005G005082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (200000000 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 200000000 ≤ (176847843 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (200000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 200000000 ≤ (176847843 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (200000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 200000000 ≤ (176847843 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082TAtanIndex]
theorem q11EdgeS005G005082TAtanRatio_exact : (q11EdgeS005G005082TAtanReduced - (q11EdgeS005G005082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082TAtanReduced * ((q11EdgeS005G005082TAtanIndex : Rat) / 4)) = q11EdgeS005G005082TAtanRatio := by
  have hBridge1 : q11EdgeS005G005082TAtanReduced = N3.frac (176847843) (200000000) := by simp only [q11EdgeS005G005082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G005082TAtanRatio = N3.frac (107391372) (1330543529) := by simp only [q11EdgeS005G005082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G005082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G005082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((176847843 : Int) * 4 - (3 : Int) * 200000000) * (200000000 : Int) = (26847843 : Int) * 200000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G005082TAtanReduced - ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (26847843) (200000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (800000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (176847843 : Int) * (3 : Int) * (800000000 : Int) = (530543529 : Int) * 200000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G005082TAtanReduced * ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (530543529) (800000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (800000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (800000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 800000000 + (530543529 : Int) * 1) * (800000000 : Int) = (1330543529 : Int) * 1 * 800000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G005082TAtanReduced * ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1330543529) (800000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (800000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1330543529 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1330543529 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (26847843 : Int) * 800000000 * (1330543529 : Int) = (107391372 : Int) * 200000000 * (1330543529 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G005082TAtanReduced - ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082TAtanReduced * ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (107391372) (1330543529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1330543529 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1330543529 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (107391372 : Int) * 1330543529 = (107391372 : Int) * 1330543529 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082TAtanReduced - ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082TAtanReduced * ((q11EdgeS005G005082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082TAtanDown_exact : rdn q11EdgeS005G005082TAtanRatio = q11EdgeS005G005082TAtanDown := by
  have hBridge1 : q11EdgeS005G005082TAtanRatio = N3.frac (107391372) (1330543529) := by simp only [q11EdgeS005G005082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1330543529 : Nat) := by decide +kernel
  have hInt3 : (88744230957 : Int) * 1330543529 ≤ (107391372 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (107391372 : Int) * 1099511627776 < ((88744230957 : Int)+1) * 1330543529 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G005082TAtanRatio * (1099511627776 : Rat)⌋ = (88744230957 : Int) := N3.floor_mul (88744230957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G005082TAtanRatio) = N3.frac (88744230957) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (88744230957 : Int) * 1099511627776 = (88744230957 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G005082TAtanRatio) = q11EdgeS005G005082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G005082TAtanUp_exact : rup q11EdgeS005G005082TAtanRatio = q11EdgeS005G005082TAtanUp := by
  have hBridge1 : q11EdgeS005G005082TAtanRatio = N3.frac (107391372) (1330543529) := by simp only [q11EdgeS005G005082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G005082TAtanRatio) = N3.frac (-107391372) (1330543529) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (107391372) (1330543529))
  have hInt3 : 0 < (1330543529 : Nat) := by decide +kernel
  have hInt4 : (-88744230958 : Int) * 1330543529 ≤ (-107391372 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-107391372 : Int) * 1099511627776 < ((-88744230958 : Int)+1) * 1330543529 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G005082TAtanRatio) * (1099511627776 : Rat)⌋ = (-88744230958 : Int) := N3.floor_mul (-88744230958 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G005082TAtanRatio) = N3.frac (88744230958) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082TAtanUp = N3.frac (44372115479) (549755813888) := by simp only [q11EdgeS005G005082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (88744230958 : Int) * 549755813888 = (44372115479 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G005082TAtanRatio) = q11EdgeS005G005082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G005082TAtanH0 : Rat := ((992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G005082TAtanH1 : Rat := ((819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G005082TAtanH2 : Rat := ((135417358293042369799951161908971835948084610525263159153857173131313002357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G005082TAtanH3 : Rat := ((15995495232279266711012852707171100523395207921271 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G005082TAtanH4 : Rat := ((13227304169007576707545295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082TAtanP1 : Rat := ((7875538528149357135849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082TAtanP2 : Rat := ((62024107108364942539643366534573016640950801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082TAtanP3 : Rat := ((488473245205990519046764489809818229948509098229613154441482365049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082TAtanP4 : Rat := ((3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082TAtanP5 : Rat := ((30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082TAtanP6 : Rat := ((238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082TAtanH6_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 6 0 = q11EdgeS005G005082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G005082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G005082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G005082TAtanH5_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 5 1 = q11EdgeS005G005082TAtanH5 := by
  have hBridge1 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (-7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-7875538528149357135849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH6)) = q11EdgeS005G005082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 5 0 q11EdgeS005G005082TAtanH6 q11EdgeS005G005082TAtanH5
    q11EdgeS005G005082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_6d1c3388b4862d08 : q11EdgeS005G005082TAtanH4 = N3.frac (13227304169007576707545295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanH4_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 4 2 = q11EdgeS005G005082TAtanH4 := by
  have hBridge1 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (-7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-7875538528149357135849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7875538528149357135849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH5) = N3.frac (-7875538528149357135849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7875538528149357135849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227304169007576707545295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH5)) = N3.frac (13227304169007576707545295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082TAtanH4 = N3.frac (13227304169007576707545295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d1c3388b4862d08
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13227304169007576707545295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227304169007576707545295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH5)) = q11EdgeS005G005082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 4 1 q11EdgeS005G005082TAtanH5 q11EdgeS005G005082TAtanH4
    q11EdgeS005G005082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_daec79b71dc2496b : q11EdgeS005G005082TAtanH3 = N3.frac (15995495232279266711012852707171100523395207921271) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanH3_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 3 3 = q11EdgeS005G005082TAtanH3 := by
  have hBridge1 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (-7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082TAtanH4 = N3.frac (13227304169007576707545295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d1c3388b4862d08
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-7875538528149357135849 : Int) * (13227304169007576707545295 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11574682622952198461097207529716098974292864495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH4) = N3.frac (-11574682622952198461097207529716098974292864495) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11574682622952198461097207529716098974292864495 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15995495232279266711012852707171100523395207921271 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH4)) = N3.frac (15995495232279266711012852707171100523395207921271) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082TAtanH3 = N3.frac (15995495232279266711012852707171100523395207921271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_daec79b71dc2496b
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (15995495232279266711012852707171100523395207921271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15995495232279266711012852707171100523395207921271 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH4)) = q11EdgeS005G005082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 3 2 q11EdgeS005G005082TAtanH4 q11EdgeS005G005082TAtanH3
    q11EdgeS005G005082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d740cbb72ad0f240 : q11EdgeS005G005082TAtanH2 = N3.frac (135417358293042369799951161908971835948084610525263159153857173131313002357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanH2_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 2 4 = q11EdgeS005G005082TAtanH2 := by
  have hBridge1 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (-7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082TAtanH3 = N3.frac (15995495232279266711012852707171100523395207921271) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_daec79b71dc2496b
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-7875538528149357135849 : Int) * (15995495232279266711012852707171100523395207921271 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-125973138978644715592549129646577954126329906831900124301300873643744079 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH3) = N3.frac (-125973138978644715592549129646577954126329906831900124301300873643744079) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-125973138978644715592549129646577954126329906831900124301300873643744079 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135417358293042369799951161908971835948084610525263159153857173131313002357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH3)) = N3.frac (135417358293042369799951161908971835948084610525263159153857173131313002357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082TAtanH2 = N3.frac (135417358293042369799951161908971835948084610525263159153857173131313002357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d740cbb72ad0f240
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135417358293042369799951161908971835948084610525263159153857173131313002357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135417358293042369799951161908971835948084610525263159153857173131313002357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH3)) = q11EdgeS005G005082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 2 3 q11EdgeS005G005082TAtanH3 q11EdgeS005G005082TAtanH2
    q11EdgeS005G005082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_262002c903367166 : q11EdgeS005G005082TAtanH1 = N3.frac (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanH1_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 1 5 = q11EdgeS005G005082TAtanH1 := by
  have hBridge1 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (-7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082TAtanH2 = N3.frac (135417358293042369799951161908971835948084610525263159153857173131313002357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d740cbb72ad0f240
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-7875538528149357135849 : Int) * (135417358293042369799951161908971835948084610525263159153857173131313002357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1066484622617061046474825664110197923518839458669197342140766031713039506989624939304774506196093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH2) = N3.frac (-1066484622617061046474825664110197923518839458669197342140766031713039506989624939304774506196093) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1066484622617061046474825664110197923518839458669197342140766031713039506989624939304774506196093 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH2)) = N3.frac (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082TAtanH1 = N3.frac (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_262002c903367166
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH2)) = q11EdgeS005G005082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 1 4 q11EdgeS005G005082TAtanH2 q11EdgeS005G005082TAtanH1
    q11EdgeS005G005082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_85faed28dcd4d589 : q11EdgeS005G005082TAtanH0 = N3.frac (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanH0_exact : hsum (-q11EdgeS005G005082TAtanDown ^ 2) 0 6 = q11EdgeS005G005082TAtanH0 := by
  have hBridge1 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (-7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082TAtanH1 = N3.frac (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_262002c903367166
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-7875538528149357135849 : Int) * (819155554961699198582658879882946970351484722731303724403188720916415475904577736940926079951993481 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2150430377882810110096110164798019201920765039914343184073011335440945420793551744286039401959733310743864297913359800123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH1) = N3.frac (-2150430377882810110096110164798019201920765039914343184073011335440945420793551744286039401959733310743864297913359800123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2150430377882810110096110164798019201920765039914343184073011335440945420793551744286039401959733310743864297913359800123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH1)) = N3.frac (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082TAtanH0 = N3.frac (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85faed28dcd4d589
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G005082TAtanDown ^ 2)) * q11EdgeS005G005082TAtanH1)) = q11EdgeS005G005082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G005082TAtanDown ^ 2) 0 5 q11EdgeS005G005082TAtanH1 q11EdgeS005G005082TAtanH0
    q11EdgeS005G005082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G005082TAtanP0_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G005082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_c330caecbfce8461 : q11EdgeS005G005082TAtanP1 = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanP1_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082TAtanP1 := by
  have hBridge1 : q11EdgeS005G005082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge9 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (7875538528149357135849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G005082TAtanP0 * (q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G005082TAtanP1 = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c330caecbfce8461
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7875538528149357135849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7875538528149357135849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082TAtanP0 * (q11EdgeS005G005082TAtanDown ^ 2)) = q11EdgeS005G005082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082TAtanDown ^ 2) 0 q11EdgeS005G005082TAtanP0 q11EdgeS005G005082TAtanP1 q11EdgeS005G005082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_42f003e84085a26b : q11EdgeS005G005082TAtanP2 = N3.frac (62024107108364942539643366534573016640950801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanP2_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082TAtanP2 := by
  have hBridge1 : q11EdgeS005G005082TAtanP1 = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c330caecbfce8461
  have hBridge2 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge9 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (7875538528149357135849 : Int) * (7875538528149357135849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62024107108364942539643366534573016640950801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G005082TAtanP1 * (q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (62024107108364942539643366534573016640950801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G005082TAtanP2 = N3.frac (62024107108364942539643366534573016640950801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42f003e84085a26b
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62024107108364942539643366534573016640950801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62024107108364942539643366534573016640950801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082TAtanP1 * (q11EdgeS005G005082TAtanDown ^ 2)) = q11EdgeS005G005082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082TAtanDown ^ 2) 1 q11EdgeS005G005082TAtanP1 q11EdgeS005G005082TAtanP2 q11EdgeS005G005082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_f4d6d84e237eef89 : q11EdgeS005G005082TAtanP3 = N3.frac (488473245205990519046764489809818229948509098229613154441482365049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanP3_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082TAtanP3 := by
  have hBridge1 : q11EdgeS005G005082TAtanP2 = N3.frac (62024107108364942539643366534573016640950801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42f003e84085a26b
  have hBridge2 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge9 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (62024107108364942539643366534573016640950801 : Int) * (7875538528149357135849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (488473245205990519046764489809818229948509098229613154441482365049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G005082TAtanP2 * (q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (488473245205990519046764489809818229948509098229613154441482365049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G005082TAtanP3 = N3.frac (488473245205990519046764489809818229948509098229613154441482365049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4d6d84e237eef89
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488473245205990519046764489809818229948509098229613154441482365049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (488473245205990519046764489809818229948509098229613154441482365049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082TAtanP2 * (q11EdgeS005G005082TAtanDown ^ 2)) = q11EdgeS005G005082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082TAtanDown ^ 2) 2 q11EdgeS005G005082TAtanP2 q11EdgeS005G005082TAtanP3 q11EdgeS005G005082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_fcc9d47796c5cedf : q11EdgeS005G005082TAtanP4 = N3.frac (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanP4_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082TAtanP4 := by
  have hBridge1 : q11EdgeS005G005082TAtanP3 = N3.frac (488473245205990519046764489809818229948509098229613154441482365049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4d6d84e237eef89
  have hBridge2 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge9 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (488473245205990519046764489809818229948509098229613154441482365049 : Int) * (7875538528149357135849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G005082TAtanP3 * (q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G005082TAtanP4 = N3.frac (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcc9d47796c5cedf
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082TAtanP3 * (q11EdgeS005G005082TAtanDown ^ 2)) = q11EdgeS005G005082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082TAtanDown ^ 2) 3 q11EdgeS005G005082TAtanP3 q11EdgeS005G005082TAtanP4 q11EdgeS005G005082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f6bfaca553a4eff : q11EdgeS005G005082TAtanP5 = N3.frac (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanP5_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082TAtanP5 := by
  have hBridge1 : q11EdgeS005G005082TAtanP4 = N3.frac (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcc9d47796c5cedf
  have hBridge2 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge9 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3846989862589926593998344587181360488524681056810271181998801504678594007189561302541601 : Int) * (7875538528149357135849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G005082TAtanP4 * (q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G005082TAtanP5 = N3.frac (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f6bfaca553a4eff
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082TAtanP4 * (q11EdgeS005G005082TAtanDown ^ 2)) = q11EdgeS005G005082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082TAtanDown ^ 2) 4 q11EdgeS005G005082TAtanP4 q11EdgeS005G005082TAtanP5 q11EdgeS005G005082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_289f6ca1b69f213c : q11EdgeS005G005082TAtanP6 = N3.frac (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanP6_exact : (q11EdgeS005G005082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082TAtanP6 := by
  have hBridge1 : q11EdgeS005G005082TAtanP5 = N3.frac (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f6bfaca553a4eff
  have hBridge2 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744230957 : Int) * (88744230957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538528149357135849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G005082TAtanDown ^ 2) = (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanDown) := pow_two q11EdgeS005G005082TAtanDown
  have hBridge9 : (q11EdgeS005G005082TAtanDown ^ 2) = N3.frac (7875538528149357135849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (30297116880226968143242345873845808071421787824306269274151069859468964160180765411798371588461747289530954249 : Int) * (7875538528149357135849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G005082TAtanP5 * (q11EdgeS005G005082TAtanDown ^ 2)) = N3.frac (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G005082TAtanP6 = N3.frac (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_289f6ca1b69f213c
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082TAtanP5 * (q11EdgeS005G005082TAtanDown ^ 2)) = q11EdgeS005G005082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082TAtanDown ^ 2) 5 q11EdgeS005G005082TAtanP5 q11EdgeS005G005082TAtanP6 q11EdgeS005G005082TAtanP5_exact hBridge19
def q11EdgeS005G005082TAtanSeries : QI := ⟨((1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947 : Rat) / (5005 * 2 ^ 520)), ((1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G005082TAtanShifted : QI := ⟨((1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G005082TAtanPositive : QI := ⟨((1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G005082TAtanValue : QI := ⟨((796089224427 : Rat) / 1099511627776), ((796089224429 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ccba20a15e420e89 : q11EdgeS005G005082TAtanSeries.lo = N3.frac (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_70de1a32259a325e : q11EdgeS005G005082TAtanSeries.hi = N3.frac (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G005082TAtanSeries_exact : atser q11EdgeS005G005082TAtanRatio = q11EdgeS005G005082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G005082TAtanRatio q11EdgeS005G005082TAtanDown q11EdgeS005G005082TAtanUp q11EdgeS005G005082TAtanH0 q11EdgeS005G005082TAtanP6 q11EdgeS005G005082TAtanSeries
    q11EdgeS005G005082TAtanDown_exact q11EdgeS005G005082TAtanUp_exact q11EdgeS005G005082TAtanH0_exact q11EdgeS005G005082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G005082TAtanSeries.lo = N3.frac (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccba20a15e420e89
      have hBridge3 : q11EdgeS005G005082TAtanSeries.hi = N3.frac (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70de1a32259a325e
      have hBridge4 : q11EdgeS005G005082TAtanDown = N3.frac (88744230957) (1099511627776) := by simp only [q11EdgeS005G005082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G005082TAtanUp = N3.frac (44372115479) (549755813888) := by simp only [q11EdgeS005G005082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G005082TAtanH0 = N3.frac (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85faed28dcd4d589
      have hBridge7 : q11EdgeS005G005082TAtanP6 = N3.frac (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_289f6ca1b69f213c
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (88744230957 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (88744230957 : Int) * (992015772685576996907432771056361552415015965199336709255730840932708389055690308188127421610893331792078856911594425149637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (88035676844195657156359688584576254471613237930492211469398937323560102573889591844913688108782030823647476780919091396593035212712609 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanH0) = N3.frac (88035676844195657156359688584576254471613237930492211469398937323560102573889591844913688108782030823647476780919091396593035212712609) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (88744230957 : Int) * (238606111282071739598446808113498131341785098721167843199172710774829128828904176864219291988597820845635464347467187741258496772401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) = N3.frac (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((88035676844195657156359688584576254471613237930492211469398937323560102573889591844913688108782030823647476780919091396593035212712609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanH0) - ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((88035676844195657156359688584576254471613237930492211469398937323560102573889591844913688108782030823647476780919091396593035212712609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21174915847367817832367325977703739636983297105572364421628944796333198631003379208860252877731144823711982693481567406889523195408593407417757 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1383571836194580405499359367744739187272020507185909577685909608351044091795505012279133320631575225620339616887433599284531434857459694206101584553019425687837 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanH0) + ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1383571836194580405499359367744739187272020507185909577685909608351044091795505012279133320631575225620339616887433599284531434857459694206101584553019425687837) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((44372115479 : Int) * 1099511627776 - (88744230957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G005082TAtanUp - q11EdgeS005G005082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((1383571836194580405499359367744739187272020507185909577685909608351044091795505012279133320631575225620339616887433599284531434857459694206101584553019425687837 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanH0) + ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G005082TAtanUp - q11EdgeS005G005082TAtanDown)) = N3.frac (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanH0) - ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G005082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanH0) + ((q11EdgeS005G005082TAtanDown * q11EdgeS005G005082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G005082TAtanUp - q11EdgeS005G005082TAtanDown)) = q11EdgeS005G005082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_3f0eddb053d49428 : q11EdgeS005G005082TAtanShifted.lo = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_c8e21daefe634d34 : q11EdgeS005G005082TAtanShifted.hi = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G005082TAtanShifted_exact : atanS q11EdgeS005G005082TAtanReduced = q11EdgeS005G005082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G005082TAtanReduced q11EdgeS005G005082TAtanRatio q11EdgeS005G005082TAtanIndex q11EdgeS005G005082TAtanSeries q11EdgeS005G005082TAtanShifted
    q11EdgeS005G005082TAtanIndex_exact q11EdgeS005G005082TAtanRatio_exact q11EdgeS005G005082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G005082TAtanShifted.lo = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0eddb053d49428
      have hBridge3 : q11EdgeS005G005082TAtanShifted.hi = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8e21daefe634d34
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
      have hBridge22 : q11EdgeS005G005082TAtanSeries.lo = N3.frac (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccba20a15e420e89
      have hBridge23 : q11EdgeS005G005082TAtanSeries.hi = N3.frac (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70de1a32259a325e
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((321750554396642193401 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1383571836194564100814156894525008264431017675306389100547138317630439437508011835716187448029584403225623763905919341057857454050556389273241119936095714014947 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G005082TAtanSeries.lo) = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1383571836210204756993690908862804081407135304546181311389947788961094172378429997831926247560277357666172394203088533074794075005051411324376422420977408018717 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G005082TAtanSeries.hi) = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G005082TAtanSeries.lo) = q11EdgeS005G005082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G005082TAtanSeries.hi) = q11EdgeS005G005082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G005082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_8a2fa5a507de9db8 : q11EdgeS005G005082TAtanPositive.lo = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c69b1256ac119e0b : q11EdgeS005G005082TAtanPositive.hi = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082TAtanPositive_exact : atanP q11EdgeS005G005082TAtanMagnitude = q11EdgeS005G005082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082TAtanMagnitude q11EdgeS005G005082TAtanReduced q11EdgeS005G005082TAtanShifted q11EdgeS005G005082TAtanPositive q11EdgeS005G005082TAtanReduced_exact q11EdgeS005G005082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G005082TAtanMagnitude = N3.frac (176847843) (200000000) := by simp only [q11EdgeS005G005082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082TAtanShifted.lo = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0eddb053d49428
  have hBridge3 : q11EdgeS005G005082TAtanShifted.hi = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8e21daefe634d34
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (200000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (176847843 : Int) * 1 ≤ (1 : Int) * 200000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082TAtanPositive.lo = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a2fa5a507de9db8
  have hBridge10 : q11EdgeS005G005082TAtanPositive.hi = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c69b1256ac119e0b
  have hInt11 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G005082TAtanShifted.lo = q11EdgeS005G005082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt17 : (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G005082TAtanShifted.hi = q11EdgeS005G005082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G005082TAtanValue_exact : atanI q11LiteralS005G005082T = q11EdgeS005G005082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G005082T q11EdgeS005G005082TAtanMagnitude q11EdgeS005G005082TAtanPositive q11EdgeS005G005082TAtanValue q11EdgeS005G005082TAtanMagnitude_exact q11EdgeS005G005082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G005082T = N3.frac (176847843) (200000000) := by simp only [q11LiteralS005G005082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082TAtanPositive.lo = N3.frac (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a2fa5a507de9db8
  have hBridge3 : q11EdgeS005G005082TAtanPositive.hi = N3.frac (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c69b1256ac119e0b
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (200000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 200000000 ≤ (176847843 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G005082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (796089224427 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120268614182209062998157144117197446726198342669409468837760768266626742923236754629844773015463915608343867114807595763678884083034697149400232205032097350197710005706162176 rfl
  have hInt11 : (1186216150598371698986825510368323601313131925278171807376432359747874835201905971829385075925470440897153466139602727174804389931713516422638478040761798384238547326595105651 : Int) * 1099511627776 < ((796089224427 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1518063385069809942943444299145015928958231001375144458298626561465488222177302860089231908193651115045674918291036219776434352818180942073790695853450590649802289994293837823 rfl
  have hBridge12 : (rdn q11EdgeS005G005082TAtanPositive.lo) = N3.frac (796089224427) 1099511627776 := root129_rdn_cert (796089224427 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((796089224429 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121978286142661002218510190687275609293671862587260688870722785576413784963769652881221374627364831918771249746925538239284637818276741493559938911741570828616121613302104063 rfl
  have hInt15 : (1186216150599863308197480071457102351521782498626168843105747758266366900312820946702198359974232341676017881861298100904583376383220341192457089210562650673906722690688744589 : Int) * 1099511627776 ≤ (796089224429 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1516353713109358003723091252574937766390757481457293238265664544155701180136769961837855306581750198735247535658918277300828599082938897729630989146741117171383878386697895936 rfl
  have hBridge16 : (rup q11EdgeS005G005082TAtanPositive.hi) = N3.frac (796089224429) 1099511627776 := root129_rup_cert (796089224429 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G005082TAtanValue.lo = N3.frac (796089224427) (1099511627776) := by simp only [q11EdgeS005G005082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G005082TAtanValue.hi = N3.frac (796089224429) (1099511627776) := by simp only [q11EdgeS005G005082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (796089224427 : Int) * 1099511627776 = (796089224427 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G005082TAtanPositive.lo) = q11EdgeS005G005082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (796089224429 : Int) * 1099511627776 = (796089224429 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G005082TAtanPositive.hi) = q11EdgeS005G005082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G005082T : QI := ⟨((796089224427 : Rat) / 549755813888), ((796089224429 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082T_exact : smul 2 (atanI q11LiteralS005G005082T) = q11EdgeS005G005082T := by
  exact q11TFromAtan082_exact q11LiteralS005G005082T q11EdgeS005G005082TAtanValue q11EdgeS005G005082T q11EdgeS005G005082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G005082TAtanValue.lo = N3.frac (796089224427) (1099511627776) := by simp only [q11EdgeS005G005082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G005082TAtanValue.hi = N3.frac (796089224429) (1099511627776) := by simp only [q11EdgeS005G005082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G005082T.lo = N3.frac (796089224427) (549755813888) := by simp only [q11EdgeS005G005082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G005082T.hi = N3.frac (796089224429) (549755813888) := by simp only [q11EdgeS005G005082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (796089224427 : Int) * (549755813888 : Int) = (796089224427 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G005082TAtanValue.lo) = N3.frac (796089224427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (796089224427 : Int) * 549755813888 = (796089224427 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G005082TAtanValue.lo) = q11EdgeS005G005082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (796089224429 : Int) * (549755813888 : Int) = (796089224429 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G005082TAtanValue.hi) = N3.frac (796089224429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (796089224429 : Int) * 549755813888 = (796089224429 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G005082TAtanValue.hi) = q11EdgeS005G005082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
