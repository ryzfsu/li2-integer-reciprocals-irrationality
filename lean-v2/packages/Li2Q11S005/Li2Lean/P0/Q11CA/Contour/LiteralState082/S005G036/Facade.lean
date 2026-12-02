/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.Edges08_08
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

def q11EdgeS005G036082PE : List EV := [q11EdgeS005G036082P00, q11EdgeS005G036082P01, q11EdgeS005G036082P02, q11EdgeS005G036082P03, q11EdgeS005G036082P04, q11EdgeS005G036082P05, q11EdgeS005G036082P06, q11EdgeS005G036082P07, q11EdgeS005G036082P08]
def q11EdgeS005G036082FE : List EV := [q11EdgeS005G036082F00, q11EdgeS005G036082F01, q11EdgeS005G036082F02, q11EdgeS005G036082F03, q11EdgeS005G036082F04]
theorem q11EdgeS005G036082PE_exact : q11PEdges q11EdgeS005G036082X q11EdgeS005G036082Y = q11EdgeS005G036082PE := by
  change [edge (q11EdgeS005G036082X - pinnedEdge 0) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 1) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 2) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 3) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 4) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 5) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 6) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 7) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X - pinnedEdge 8) q11EdgeS005G036082Y] = q11EdgeS005G036082PE
  rw [q11EdgeS005G036082P00_exact, q11EdgeS005G036082P01_exact, q11EdgeS005G036082P02_exact, q11EdgeS005G036082P03_exact, q11EdgeS005G036082P04_exact, q11EdgeS005G036082P05_exact, q11EdgeS005G036082P06_exact, q11EdgeS005G036082P07_exact, q11EdgeS005G036082P08_exact]
  rfl
theorem q11EdgeS005G036082FE_exact : q11FEdges q11EdgeS005G036082X q11EdgeS005G036082Y = q11EdgeS005G036082FE := by
  change [edge (q11EdgeS005G036082X + frequencyEdge 0) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X + frequencyEdge 1) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X + frequencyEdge 2) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X + frequencyEdge 3) q11EdgeS005G036082Y, edge (q11EdgeS005G036082X + frequencyEdge 4) q11EdgeS005G036082Y] = q11EdgeS005G036082FE
  rw [q11EdgeS005G036082F00_exact, q11EdgeS005G036082F01_exact, q11EdgeS005G036082F02_exact, q11EdgeS005G036082F03_exact, q11EdgeS005G036082F04_exact]
  rfl
def q11EdgeS005G036082W : QI := ⟨((-83462702941648470774605798974931494102621642295485229 : Rat) / 91165920252605887713577533440000000000000000000000000), ((-20865675716556528699770855182941144871572366824619229 : Rat) / 22791480063151471928394383360000000000000000000000000)⟩
def q11EdgeS005G036082D : QI := ⟨((448535771013179527798828196976570390868685330099 : Rat) / 186707804677336858037406788485120000000000000000), ((448535771418359873384375650669973809659204539571 : Rat) / 186707804677336858037406788485120000000000000000)⟩
theorem q11EdgeS005G036082WCore_exact : q11WIcore q11EdgeS005G036082X q11EdgeS005G036082PE q11EdgeS005G036082FE q11EdgeS005G036082E0 q11EdgeS005G036082E2 q11LiteralS005G036082FS48 = q11EdgeS005G036082W := by
  exact q11WICore082_exact q11EdgeS005G036082X q11EdgeS005G036082PE q11EdgeS005G036082FE q11EdgeS005G036082E0 q11EdgeS005G036082E2 q11LiteralS005G036082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G036082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G036082X = (Li2Lean.P0.Q11Data.N3.frac (-89238703287522527088071) (679239036534770486605000)) := by unfold q11EdgeS005G036082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G036082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (269250991051) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (134625495531) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G036082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (638173849727) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (638173849729) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G036082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22131445557) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (354103128913) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G036082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (753318621871) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (753318621873) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G036082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (777075205789) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (24283600181) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G036082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (391103833883) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (97775958471) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G036082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (385428275327) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (48178534417) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G036082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (744736090153) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (186184022539) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G036082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (352623042261) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (705246084525) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G036082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-526430498469) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-131607624577) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G036082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-709854919443) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-709854919439) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G036082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14698076769) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-14698076451) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G036082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1126318039739) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (35197438763) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G036082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1306098929963) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (653049464983) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G036082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (56490541093) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (112981082187) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G036082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (241790315691) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (120895157847) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G036082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-349938230843) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-87484557691) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G036082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((269250991051 : Int) * (1099511627776) - (705246084525) * (549755813888)) * (1099511627776) = (-166744102423) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (269250991051) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (705246084525) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-166744102423) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((134625495531 : Int) * (549755813888) - (352623042261) * (274877906944)) * (549755813888) = (-83372051199) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (134625495531) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (352623042261) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-83372051199) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-166744102423) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-83372051199) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((56490541093 : Int) * (549755813888) - (120895157847) * (274877906944)) * (549755813888) = (-7914075661) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (56490541093) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (120895157847) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-7914075661) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((112981082187 : Int) * (1099511627776) - (241790315691) * (549755813888)) * (1099511627776) = (-15828151317) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (112981082187) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (241790315691) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-15828151317) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7914075661) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-15828151317) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-166744102423 : Int) * (549755813888) + (-7914075661) * (1099511627776)) * (1099511627776) = (-182572253745) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-166744102423) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (-7914075661) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-182572253745) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-83372051199 : Int) * (1099511627776) + (-15828151317) * (549755813888)) * (1099511627776) = (-182572253715) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-83372051199) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (-15828151317) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-182572253715) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-182572253745) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-182572253715) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (44514609498342718610145280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-89238703287522527088071 : Int) * (157148464642155793327314923)) * (44514609498342718610145280000000000000000000000000) = (-14023725208291065802388645055723496659900373583533) * (679239036534770486605000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-89238703287522527088071) (679239036534770486605000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-14023725208291065802388645055723496659900373583533) (44514609498342718610145280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-89238703287522527088071 : Int) * (1257187716482548928405104471)) * (356116875986741748881162240000000000000000000000000) = (-112189801607904177772055180246053396874484172865441) * (679239036534770486605000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-89238703287522527088071) (679239036534770486605000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-112189801607904177772055180246053396874484172865441) (356116875986741748881162240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (679239036534770486605000) := by decide +kernel
      have hN3W0077 : (-89238703287522527088071 : Int) * 1 < (0 : Int) * (679239036534770486605000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-89238703287522527088071) (679239036534770486605000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14023725208291065802388645055723496659900373583533) (44514609498342718610145280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-112189801607904177772055180246053396874484172865441) (356116875986741748881162240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-526430498469 : Int) * (549755813888) - (112981082187) * (1099511627776)) * (1099511627776) = (-752392662843) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-526430498469) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (112981082187) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-752392662843) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-131607624577 : Int) * (274877906944) - (56490541093) * (274877906944)) * (137438953472) = (-94049082835) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-131607624577) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (56490541093) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-94049082835) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-752392662843) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-94049082835) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (44514609498342718610145280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (11128652374585679652536320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-14023725208291065802388645055723496659900373583533 : Int) * (1099511627776) + (-752392662843) * (44514609498342718610145280000000000000000000000000)) * (11128652374585679652536320000000000000000000000000) = (-11121236299715249711446023386198582347309993298227) * (44514609498342718610145280000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-14023725208291065802388645055723496659900373583533) (44514609498342718610145280000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-752392662843) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-11121236299715249711446023386198582347309993298227) (11128652374585679652536320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-112189801607904177772055180246053396874484172865441 : Int) * (137438953472) + (-94049082835) * (356116875986741748881162240000000000000000000000000)) * (356116875986741748881162240000000000000000000000000) = (-355879561479670156975954193479905783349093547865441) * (356116875986741748881162240000000000000000000000000) * (137438953472) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-112189801607904177772055180246053396874484172865441) (356116875986741748881162240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-94049082835) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-355879561479670156975954193479905783349093547865441) (356116875986741748881162240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11121236299715249711446023386198582347309993298227) (11128652374585679652536320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-355879561479670156975954193479905783349093547865441) (356116875986741748881162240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (11128652374585679652536320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (11128652374585679652536320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-11121236299715249711446023386198582347309993298227 : Int) * (2000000000000000000000) + (1693147180559945309417) * (11128652374585679652536320000000000000000000000000)) * (11128652374585679652536320000000000000000000000000) = (-1700013103984507776767593268301436971694730578227) * (11128652374585679652536320000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-11121236299715249711446023386198582347309993298227) (11128652374585679652536320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1700013103984507776767593268301436971694730578227) (11128652374585679652536320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-355879561479670156975954193479905783349093547865441 : Int) * (1000000000000000000000) + (846573590279972654709) * (356116875986741748881162240000000000000000000000000)) * (356116875986741748881162240000000000000000000000000) = (-54400419216286415066066371269203760454964559705441) * (356116875986741748881162240000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-355879561479670156975954193479905783349093547865441) (356116875986741748881162240000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-54400419216286415066066371269203760454964559705441) (356116875986741748881162240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1700013103984507776767593268301436971694730578227) (11128652374585679652536320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-54400419216286415066066371269203760454964559705441) (356116875986741748881162240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((269250991051 : Int) * (1099511627776) - (638173849729) * (549755813888)) * (1099511627776) = (-99671867627) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (269250991051) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (638173849729) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-99671867627) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((134625495531 : Int) * (1099511627776) - (638173849727) * (274877906944)) * (1099511627776) = (-99671867603) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (134625495531) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (638173849727) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-99671867603) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-99671867627) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-99671867603) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-99671867627)) * (103079215104000000000000) = (-697703073389) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-99671867627) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-99671867603)) * (103079215104000000000000) = (-697703073221) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-99671867603) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((638173849727 : Int) * (549755813888) - (354103128913) * (1099511627776)) * (1099511627776) = (-70032408099) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (638173849727) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (354103128913) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-70032408099) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((638173849729 : Int) * (34359738368) - (22131445557) * (1099511627776)) * (1099511627776) = (-70032408095) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (638173849729) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (22131445557) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-70032408095) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-70032408099) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-70032408095) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-70032408099)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-70032408099) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-70032408095)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-70032408095) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((22131445557 : Int) * (1099511627776) - (753318621873) * (34359738368)) * (1099511627776) = (-45112364049) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (22131445557) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (753318621873) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-45112364049) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((354103128913 : Int) * (1099511627776) - (753318621871) * (549755813888)) * (1099511627776) = (-45112364045) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (354103128913) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (753318621871) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-45112364045) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-45112364049) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-45112364045) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-45112364049)) * (5497558138880000000000) = (-64782952549036432799) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-45112364049) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-64782952549036432799) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-45112364045)) * (3298534883328000000000) = (-38869771525975374677) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-45112364045) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-38869771525975374677) (3298534883328000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-64782952549036432799) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (-38869771525975374677) (3298534883328000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((753318621871 : Int) * (34359738368) - (24283600181) * (1099511627776)) * (1099511627776) = (-23756583921) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (753318621871) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24283600181) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-23756583921) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((753318621873 : Int) * (1099511627776) - (777075205789) * (1099511627776)) * (274877906944) = (-5939145979) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (753318621873) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (777075205789) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5939145979) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-23756583921) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5939145979) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-23756583921)) * (137438953472000000000000) = (-1638722305325765769403) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-23756583921) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1638722305325765769403) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-5939145979)) * (103079215104000000000000) = (-1229041728735650408891) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5939145979) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-1229041728735650408891) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1638722305325765769403) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1229041728735650408891) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((777075205789 : Int) * (137438953472) - (97775958471) * (1099511627776)) * (1099511627776) = (-5132461979) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (777075205789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (97775958471) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-5132461979) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((24283600181 : Int) * (549755813888) - (391103833883) * (34359738368)) * (549755813888) = (-2566230987) * (34359738368) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (24283600181) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (391103833883) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2566230987) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5132461979) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-2566230987) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-5132461979)) * (8246337208320000000000) = (-26776484434657933423) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5132461979) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-26776484434657933423) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-2566230987)) * (1374389534720000000000) = (-4462747401428752373) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2566230987) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-4462747401428752373) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-26776484434657933423) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4462747401428752373) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((391103833883 : Int) * (68719476736) - (48178534417) * (549755813888)) * (549755813888) = (5675558547) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (391103833883) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (48178534417) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (5675558547) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((97775958471 : Int) * (549755813888) - (385428275327) * (137438953472)) * (549755813888) = (5675558557) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (97775958471) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (385428275327) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5675558557) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5675558547) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (5675558557) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (5675558547)) * (17179869184000000000000) = (152132782192907011819) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5675558547) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (152132782192907011819) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5675558557)) * (51539607552000000000000) = (456398347382868050767) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5675558557) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (456398347382868050767) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (152132782192907011819) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (456398347382868050767) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((385428275327 : Int) * (274877906944) - (186184022539) * (549755813888)) * (549755813888) = (13060230249) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (385428275327) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (186184022539) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (13060230249) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((48178534417 : Int) * (1099511627776) - (744736090153) * (68719476736)) * (1099511627776) = (26120460519) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (48178534417) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (744736090153) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26120460519) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13060230249) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (26120460519) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (13060230249)) * (17179869184000000000000) = (408132195276896589917) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13060230249) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (408132195276896589917) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (26120460519)) * (34359738368000000000000) = (816264391210043179827) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26120460519) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (816264391210043179827) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (408132195276896589917) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (816264391210043179827) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((744736090153 : Int) * (1099511627776) - (705246084525) * (1099511627776)) * (274877906944) = (9872501407) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (744736090153) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (705246084525) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9872501407) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((186184022539 : Int) * (549755813888) - (352623042261) * (274877906944)) * (549755813888) = (19745002817) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (186184022539) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (352623042261) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19745002817) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9872501407) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (19745002817) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (9872501407)) * (25769803776000000000000) = (925547006896377498593) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9872501407) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (925547006896377498593) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (19745002817)) * (51539607552000000000000) = (1851094014074004997183) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19745002817) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1851094014074004997183) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (925547006896377498593) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1851094014074004997183) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-709854919443 : Int) * (274877906944) - (-131607624577) * (1099511627776)) * (1099511627776) = (-183424421135) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-709854919443) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-131607624577) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-183424421135) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-709854919439 : Int) * (1099511627776) - (-526430498469) * (1099511627776)) * (549755813888) = (-91712210485) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-709854919439) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-526430498469) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-91712210485) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-183424421135) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-91712210485) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-183424421135)) * (41231686041600000000000) = (-5352659937578878203557) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-183424421135) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5352659937578878203557) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-91712210485)) * (20615843020800000000000) = (-2676329966381938278727) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-91712210485) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-2676329966381938278727) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5352659937578878203557) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2676329966381938278727) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((-14698076769 : Int) * (1099511627776) - (-709854919439) * (549755813888)) * (1099511627776) = (680458765901) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (-14698076769) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-709854919439) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (680458765901) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((-14698076451 : Int) * (1099511627776) - (-709854919443) * (549755813888)) * (1099511627776) = (680458766541) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (-14698076451) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-709854919443) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (680458766541) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (680458765901) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (680458766541) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (680458765901)) * (329853488332800000000000) = (44371265101203086155481) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (680458765901) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (44371265101203086155481) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (680458766541)) * (109951162777600000000000) = (14790421714312040469107) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (680458766541) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14790421714312040469107) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (44371265101203086155481) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (14790421714312040469107) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((1126318039739 : Int) * (549755813888) - (-14698076451) * (1099511627776)) * (1099511627776) = (1155714192641) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1126318039739) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-14698076451) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1155714192641) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((35197438763 : Int) * (549755813888) - (-14698076769) * (34359738368)) * (549755813888) = (577857096977) * (34359738368) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (35197438763) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (-14698076769) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (577857096977) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1155714192641) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (577857096977) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1155714192641)) * (549755813888000000000000) = (2576293333238738563549) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1155714192641) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2576293333238738563549) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (577857096977)) * (274877906944000000000000) = (1288146668082825025453) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (577857096977) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1288146668082825025453) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2576293333238738563549) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1288146668082825025453) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((1306098929963 : Int) * (34359738368) - (35197438763) * (549755813888)) * (549755813888) = (742939909755) * (549755813888) * (34359738368) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (1306098929963) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (35197438763) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (742939909755) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((653049464983 : Int) * (1099511627776) - (1126318039739) * (274877906944)) * (1099511627776) = (1485879820193) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (653049464983) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1126318039739) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1485879820193) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (742939909755) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1485879820193) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (742939909755)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (742939909755) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1485879820193)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1485879820193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-182572253745 : Int) * (356116875986741748881162240000000000000000000000000) - (-54400419216286415066066371269203760454964559705441) * (1099511627776)) * (356116875986741748881162240000000000000000000000000) = (-4732252965670564111306171868215463330435830919559) * (1099511627776) * (356116875986741748881162240000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-182572253745) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-54400419216286415066066371269203760454964559705441) (356116875986741748881162240000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4732252965670564111306171868215463330435830919559) (356116875986741748881162240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (11128652374585679652536320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (44514609498342718610145280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-182572253715 : Int) * (11128652374585679652536320000000000000000000000000) - (-1700013103984507776767593268301436971694730578227) * (1099511627776)) * (44514609498342718610145280000000000000000000000000) = (-591531605592017245394187732804915622589974171467) * (1099511627776) * (11128652374585679652536320000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-182572253715) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-1700013103984507776767593268301436971694730578227) (11128652374585679652536320000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-591531605592017245394187732804915622589974171467) (44514609498342718610145280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4732252965670564111306171868215463330435830919559) (356116875986741748881162240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-591531605592017245394187732804915622589974171467) (44514609498342718610145280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-697703073389) * (1)) * (103079215104000000000000) = (-697703073389) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (-697703073221) * (1)) * (103079215104000000000000) = (-697703073221) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-697703073389 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-697703073389) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-697703073221 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-697703073221) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-697703073389 : Int) * (5497558138880000000000) + (-64782952549036432799) * (103079215104000000000000)) * (412316860416000000000000) = (-4858721443968544753481) * (103079215104000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-697703073389) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-64782952549036432799) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4858721443968544753481) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-697703073221 : Int) * (3298534883328000000000) + (-38869771525975374677) * (103079215104000000000000)) * (137438953472000000000000) = (-1619573814512578042503) * (103079215104000000000000) * (3298534883328000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-697703073221) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-38869771525975374677) (3298534883328000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1619573814512578042503) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4858721443968544753481) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1619573814512578042503) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-4858721443968544753481 : Int) * (137438953472000000000000) + (-1638722305325765769403) * (412316860416000000000000)) * (41231686041600000000000) = (-977488835994584206169) * (412316860416000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-4858721443968544753481) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1638722305325765769403) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-977488835994584206169) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-1619573814512578042503 : Int) * (103079215104000000000000) + (-1229041728735650408891) * (137438953472000000000000)) * (412316860416000000000000) = (-9774888358480335763073) * (137438953472000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-1619573814512578042503) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1229041728735650408891) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9774888358480335763073) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-977488835994584206169) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9774888358480335763073) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-977488835994584206169 : Int) * (8246337208320000000000) + (-26776484434657933423) * (41231686041600000000000)) * (10307921510400000000000) = (-277842814541968468321) * (41231686041600000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-977488835994584206169) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-26776484434657933423) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-277842814541968468321) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-9774888358480335763073 : Int) * (1374389534720000000000) + (-4462747401428752373) * (412316860416000000000000)) * (412316860416000000000000) = (-11113712578908961474973) * (412316860416000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-9774888358480335763073) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4462747401428752373) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11113712578908961474973) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-277842814541968468321) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11113712578908961474973) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-277842814541968468321 : Int) * (17179869184000000000000) + (152132782192907011819) * (10307921510400000000000)) * (12884901888000000000000) = (-233203931532780326537) * (10307921510400000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-277842814541968468321) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (152132782192907011819) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-233203931532780326537) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-11113712578908961474973 : Int) * (51539607552000000000000) + (456398347382868050767) * (412316860416000000000000)) * (137438953472000000000000) = (-2487508599948672356279) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-11113712578908961474973) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (456398347382868050767) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2487508599948672356279) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-233203931532780326537) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2487508599948672356279) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-233203931532780326537 : Int) * (17179869184000000000000) + (408132195276896589917) * (12884901888000000000000)) * (51539607552000000000000) = (291580859699568463603) * (12884901888000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-233203931532780326537) (12884901888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (408132195276896589917) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (291580859699568463603) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-2487508599948672356279 : Int) * (34359738368000000000000) + (816264391210043179827) * (137438953472000000000000)) * (137438953472000000000000) = (777548964891500363029) * (137438953472000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-2487508599948672356279) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (816264391210043179827) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (777548964891500363029) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (291580859699568463603) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (777548964891500363029) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((291580859699568463603 : Int) * (25769803776000000000000) + (925547006896377498593) * (51539607552000000000000)) * (51539607552000000000000) = (2142674873492323460789) * (51539607552000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (291580859699568463603) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (925547006896377498593) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2142674873492323460789) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((777548964891500363029 : Int) * (51539607552000000000000) + (1851094014074004997183) * (137438953472000000000000)) * (412316860416000000000000) = (17141399007266541066551) * (137438953472000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (777548964891500363029) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1851094014074004997183) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17141399007266541066551) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2142674873492323460789) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17141399007266541066551) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (2142674873492323460789)) * (25769803776000000000000) = (2142674873492323460789) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2142674873492323460789) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2142674873492323460789) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (17141399007266541066551)) * (206158430208000000000000) = (17141399007266541066551) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17141399007266541066551) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17141399007266541066551) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2142674873492323460789) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17141399007266541066551) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (356116875986741748881162240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (34187220094727207892591575040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-4732252965670564111306171868215463330435830919559 : Int) * (206158430208000000000000) - (17141399007266541066551) * (356116875986741748881162240000000000000000000000000)) * (34187220094727207892591575040000000000000000000000000) = (-3296851789234109661839910366030982809567873703824539) * (356116875986741748881162240000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-4732252965670564111306171868215463330435830919559) (356116875986741748881162240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17141399007266541066551) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3296851789234109661839910366030982809567873703824539) (34187220094727207892591575040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (44514609498342718610145280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (4273402511840900986573946880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-591531605592017245394187732804915622589974171467 : Int) * (25769803776000000000000) - (2142674873492323460789) * (44514609498342718610145280000000000000000000000000)) * (4273402511840900986573946880000000000000000000000000) = (-412106471802406659864556082960158415205977608351457) * (44514609498342718610145280000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-591531605592017245394187732804915622589974171467) (44514609498342718610145280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2142674873492323460789) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-412106471802406659864556082960158415205977608351457) (4273402511840900986573946880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3296851789234109661839910366030982809567873703824539) (34187220094727207892591575040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-412106471802406659864556082960158415205977608351457) (4273402511840900986573946880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (41231686041600000000000) + (-5352659937578878203557) * (1)) * (41231686041600000000000) = (-5352659937578878203557) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-5352659937578878203557) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5352659937578878203557) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (20615843020800000000000) + (-2676329966381938278727) * (1)) * (20615843020800000000000) = (-2676329966381938278727) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-2676329966381938278727) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2676329966381938278727) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5352659937578878203557) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2676329966381938278727) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (13194139533312000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-5352659937578878203557 : Int) * (329853488332800000000000) + (44371265101203086155481) * (41231686041600000000000)) * (13194139533312000000000) = (61999424022882421081) * (41231686041600000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-5352659937578878203557) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (44371265101203086155481) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (61999424022882421081) (13194139533312000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-2676329966381938278727 : Int) * (109951162777600000000000) + (14790421714312040469107) * (20615843020800000000000)) * (329853488332800000000000) = (1549985680825108947689) * (20615843020800000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-2676329966381938278727) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14790421714312040469107) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1549985680825108947689) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (61999424022882421081) (13194139533312000000000)), (Li2Lean.P0.Q11Data.N3.frac (1549985680825108947689) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (13194139533312000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((61999424022882421081 : Int) * (549755813888000000000000) + (2576293333238738563549) * (13194139533312000000000)) * (412316860416000000000000) = (3869702000644129581443) * (13194139533312000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (61999424022882421081) (13194139533312000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2576293333238738563549) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3869702000644129581443) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((1549985680825108947689 : Int) * (274877906944000000000000) + (1288146668082825025453) * (329853488332800000000000)) * (1649267441664000000000000) = (15478808412622494891163) * (329853488332800000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (1549985680825108947689) (329853488332800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1288146668082825025453) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15478808412622494891163) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3869702000644129581443) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15478808412622494891163) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((3869702000644129581443 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (3869702000644129581443) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (3869702000644129581443) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (3869702000644129581443) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((15478808412622494891163 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (15478808412622494891163) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (15478808412622494891163) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (15478808412622494891163) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3869702000644129581443) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15478808412622494891163) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (34187220094727207892591575040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (273497760757817663140732600320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-3296851789234109661839910366030982809567873703824539 : Int) * (1649267441664000000000000) - (15478808412622494891163) * (34187220094727207892591575040000000000000000000000000)) * (273497760757817663140732600320000000000000000000000000) = (-28941662681279128165977139436056545099680590948955687) * (34187220094727207892591575040000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-3296851789234109661839910366030982809567873703824539) (34187220094727207892591575040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (15478808412622494891163) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-28941662681279128165977139436056545099680590948955687) (273497760757817663140732600320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (4273402511840900986573946880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (68374440189454415785183150080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-412106471802406659864556082960158415205977608351457 : Int) * (412316860416000000000000) - (3869702000644129581443) * (4273402511840900986573946880000000000000000000000000)) * (68374440189454415785183150080000000000000000000000000) = (-7235415623690604306333685903693820797609854380107687) * (4273402511840900986573946880000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-412106471802406659864556082960158415205977608351457) (4273402511840900986573946880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3869702000644129581443) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7235415623690604306333685903693820797609854380107687) (68374440189454415785183150080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-28941662681279128165977139436056545099680590948955687) (273497760757817663140732600320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7235415623690604306333685903693820797609854380107687) (68374440189454415785183150080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (274877906944) - (-87484557691) * (51539607552000000000000)) * (51539607552000000000000) = (20865368137487958314171) * (51539607552000000000000) * (274877906944) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-87484557691) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (20865368137487958314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-349938230843) * (103079215104000000000000)) * (103079215104000000000000) = (41730736282466719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-349938230843) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41730736282466719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G036082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20865368137487958314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41730736282466719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20865368137487958314171)) * (25769803776000000000000) = (20865368137487958314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20865368137487958314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20865368137487958314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41730736282466719454039)) * (51539607552000000000000) = (41730736282466719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41730736282466719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41730736282466719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G036082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20865368137487958314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41730736282466719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (273497760757817663140732600320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (91165920252605887713577533440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-28941662681279128165977139436056545099680590948955687 : Int) * (51539607552000000000000) - (41730736282466719454039) * (273497760757817663140732600320000000000000000000000000)) * (91165920252605887713577533440000000000000000000000000) = (-83462702941648470774605798974931494102621642295485229) * (273497760757817663140732600320000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-28941662681279128165977139436056545099680590948955687) (273497760757817663140732600320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41730736282466719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-83462702941648470774605798974931494102621642295485229) (91165920252605887713577533440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (68374440189454415785183150080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (22791480063151471928394383360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-7235415623690604306333685903693820797609854380107687 : Int) * (25769803776000000000000) - (20865368137487958314171) * (68374440189454415785183150080000000000000000000000000)) * (22791480063151471928394383360000000000000000000000000) = (-20865675716556528699770855182941144871572366824619229) * (68374440189454415785183150080000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-7235415623690604306333685903693820797609854380107687) (68374440189454415785183150080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20865368137487958314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-20865675716556528699770855182941144871572366824619229) (22791480063151471928394383360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G036082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-83462702941648470774605798974931494102621642295485229) (91165920252605887713577533440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20865675716556528699770855182941144871572366824619229) (22791480063151471928394383360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G036082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-83462702941648470774605798974931494102621642295485229) (91165920252605887713577533440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20865675716556528699770855182941144871572366824619229) (22791480063151471928394383360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G036082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G036082FS48.v))) q11EdgeS005G036082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082E0.g q11EdgeS005G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F00.g q11EdgeS005G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P00.g q11EdgeS005G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P01.g q11EdgeS005G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P02.g q11EdgeS005G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P03.g q11EdgeS005G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P04.g q11EdgeS005G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P05.g q11EdgeS005G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P06.g q11EdgeS005G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082P07.g q11EdgeS005G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F01.g q11EdgeS005G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F02.g q11EdgeS005G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F03.g q11EdgeS005G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G036082F04.g q11EdgeS005G036082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G036082FS48.v))) = q11EdgeS005G036082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G036082DCore_exact : q11DIcore q11EdgeS005G036082Xp q11EdgeS005G036082Yp q11EdgeS005G036082PE q11EdgeS005G036082FE q11EdgeS005G036082E0 q11EdgeS005G036082E2 q11LiteralS005G036082FS48 = q11EdgeS005G036082D := by
  refine q11DICore082_exact q11EdgeS005G036082Xp q11EdgeS005G036082Yp q11EdgeS005G036082PE q11EdgeS005G036082FE q11EdgeS005G036082E0 q11EdgeS005G036082E2 q11LiteralS005G036082FS48 q11EdgeGlobals082L11 q11EdgeS005G036082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G036082Xp = N3.frac (-29688258928032600000) (135847807306954097321) := by simp only [q11EdgeS005G036082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G036082Yp = N3.frac (-30651147873292488286509) (27169561461390819464200) := by simp only [q11EdgeS005G036082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G036082FS48.c0 = N3.frac (-931892984747164988222175212834917932984896296742573199401065446295283841713650688367358810018123077170080701377961859579109010571459967228343222962102918264605424504122715351675298614408637129273475819594101896334095139773330570982347418526607143461909403953313311806334680634394755878066431690933084098999359521343302347702163008182012483378737078259844019978370163690225999824905604231236307686638406818043669281753716246166386005459077155973584188819177873822391136114493721422102595331982915642625804570783025964485016820688421869642413748709290924646292142447894681385089190667843969920749881607932316686236269946730483102155305889599398176286163734185050478070265612914895575423969725204961755798736433708526963408625184748756055539638617832954104740811456637012480521243656175772334024352762512088515230741844795416924931017309426853724460636654950051961246279811978073279389271352913471997241336841786065459201352634576165355972663979084116710493849426253439) (2435153720389263684050432226909831423319843824661967282607555216309977755509777101538839177393754821078835193141921512042109869153823368756259500777157859896295889799540656377745081888496065583610539357301671088205453156368351303307221951050766957295431459167383516693050449947162372999705538422031417840618921642476540243194667397166529148425230031599388330434396101665695986984525407355222381158438351405582985786669550320348472837727809647522315475972894678122753053823579164708951040858726630804527802033260926035923883374189237528734914896318815505957347407163860646385038377571945289328650225484248543535153074318011719060952383247623843270642000374395213409140742155068162063387794461361264094859454752319514004351487599746822678822465073351040661683673281982302279819452757347711914321479018951566254726647523802660510873461739194015757374460217229462049925308933545325470864418962172089329361535921773632759634767767040079065248236688292011289506150573746561) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G036082FS48.c1 = N3.frac (176982719674992245070137545476775742157001795580606891669791424094218704019135473949255812257151114890859512660335738468134872973501199646246577176829389696877022365099609308128457764076541395407252873470780918160463340313117348780193507319934282014896689694100869696378244123457601730037803748108750525475965146484624218834784489564485340456202687944043783837739363994227337196677169115861662297358042410445945429368475920844101037278663018873700464685506109960565822347598383840679079474916009456613526754264462804934928504478416260403323494680373188966358031040660400656931191136634485165516221389674890052342049015746046553502255890698729055160747139632013221428940442925106030274410193373890558191235101403725094874157705339516713340046689811433947210339019229166095636648000682445999160230701920567138225905902549191583474926930242463381393347426509641989616777587571537188390093696965534532227327916286565623163663571148183156625187613632138349468253612049822187116391127216936919) (330810293370253069902953362305374354848684592968244061913795982959958524821879504770960891967395707658327335589797197266049924949921116537307444955944640489207632912768959301197726798458192242192202699253809615210492315898817252162675486192190232741631633668052015736648873377615110142370127389928125143887692630204232181704059341268419942793225551132818920242274618644865174157103375721035791688004069586848458613359345206598612404303941661594976664026806464595995229351060704884415662259644656042867569220856101333537258744724930760669874748862626060417199400259422029758592634648541789266816473421964681749055194340251794793573795511467325647566442462251464218000990349424415310284786759536411194090727134431406190657418099792428558319708126064633884864074681924866861838936102825130276016216178506388199383737122109314571441044950221289141571494331209293620231372827480890639486636266488631300112554690679418080945882435139325927699837150223154262740281443081163734883608872783063081) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G036082FS48.s0 = N3.frac (-2249788680499724698380738564241361996356472491937176988928299588795777303864664078840657570433362501839521681774788658528939305123111500872732033105090468015022116243295972354840866617167016138901525176805507354763913078793620422804923307069687150687358757273916397971317580282864390826869245541066295299226610432104692766366496075642436029033467440965750409015638767738114823500069145651186301164850656695155278821519868549023039243730118986665646898529391394392239870977111421200849079097013487797467711300425854126992922861924894918442411200470014276010212067409025677275374345449885846068312336651431346450343603032574319348445390437116322534678847777378298302414598728967069565029393088789989970013967423234098652622414818474350046608969472779618919415387017263465694962060951983322667668903642366964595439338014015153514793964197204840786047252685382947338754690649938322593216096908334538059370302830488059905151919374427113804007157148734014346787296000000000) (2435153720389263684050432226909831423319843824661967282607555216309977755509777101538839177393754821078835193141921512042109869153823368756259500777157859896295889799540656377745081888496065583610539357301671088205453156368351303307221951050766957295431459167383516693050449947162372999705538422031417840618921642476540243194667397166529148425230031599388330434396101665695986984525407355222381158438351405582985786669550320348472837727809647522315475972894678122753053823579164708951040858726630804527802033260926035923883374189237528734914896318815505957347407163860646385038377571945289328650225484248543535153074318011719060952383247623843270642000374395213409140742155068162063387794461361264094859454752319514004351487599746822678822465073351040661683673281982302279819452757347711914321479018951566254726647523802660510873461739194015757374460217229462049925308933545325470864418962172089329361535921773632759634767767040079065248236688292011289506150573746561) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G036082FS48.s1 = N3.frac (279486255719589930403374446131570251093412105891818676375391676935323952946546616385316238519816095612315888089508858806802667093621694202856429916506338656867126399004588491832079738558875108022365614352329657427394231844988827908349696362051491709928348545764431396107420303146133054146288749432202825333324764281512377051266136900014059695080777274217239677113077175765429648543491991473185183796038927508575855538037411563706242047601319009118725335724582408822949310799916213004347365334321851130444292610729723689712854470089978066654523377814005158672318442661885539388936058511477555247243603333303166459415723644857243158796682199849575202709772282525901437998248247208663498174437285568743671201060139533979404139921333965790763935838958378667170257533173974798173877213613871367963855877594401328844684928430136839675158322766085806943304695263473329369183034373371488453835245337220183884796456120902281507883657555538129358742280403071832412798889156768022988568058000000000) (330810293370253069902953362305374354848684592968244061913795982959958524821879504770960891967395707658327335589797197266049924949921116537307444955944640489207632912768959301197726798458192242192202699253809615210492315898817252162675486192190232741631633668052015736648873377615110142370127389928125143887692630204232181704059341268419942793225551132818920242274618644865174157103375721035791688004069586848458613359345206598612404303941661594976664026806464595995229351060704884415662259644656042867569220856101333537258744724930760669874748862626060417199400259422029758592634648541789266816473421964681749055194340251794793573795511467325647566442462251464218000990349424415310284786759536411194090727134431406190657418099792428558319708126064633884864074681924866861838936102825130276016216178506388199383737122109314571441044950221289141571494331209293620231372827480890639486636266488631300112554690679418080945882435139325927699837150223154262740281443081163734883608872783063081) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G036082FS48.v.lo = N3.frac (-349938230843) (1099511627776) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G036082FS48.v.hi = N3.frac (-87484557691) (274877906944) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G036082FS48.d.lo = N3.frac (26076392283) (1099511627776) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G036082FS48.d.hi = N3.frac (3259549149) (137438953472) := by simp only [q11LiteralS005G036082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G036082P00.g.lo = N3.frac (269250991051) (549755813888) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G036082P00.g.hi = N3.frac (134625495531) (274877906944) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G036082P00.l.lo = N3.frac (-931326155193) (1099511627776) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G036082P00.l.hi = N3.frac (-1862652310273) (2199023255552) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G036082P00.a.lo = N3.frac (-1205711988643) (1099511627776) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G036082P00.a.hi = N3.frac (-1205711988641) (1099511627776) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G036082PE.getD 0 dflt).g.lo = q11EdgeS005G036082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G036082PE.getD 0 dflt).g.lo = N3.frac (269250991051) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G036082PE.getD 0 dflt).g.hi = q11EdgeS005G036082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G036082PE.getD 0 dflt).g.hi = N3.frac (134625495531) (274877906944) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G036082PE.getD 0 dflt).l.lo = q11EdgeS005G036082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G036082PE.getD 0 dflt).l.lo = N3.frac (-931326155193) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G036082PE.getD 0 dflt).l.hi = q11EdgeS005G036082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G036082PE.getD 0 dflt).l.hi = N3.frac (-1862652310273) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G036082PE.getD 0 dflt).a.lo = q11EdgeS005G036082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G036082PE.getD 0 dflt).a.lo = N3.frac (-1205711988643) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G036082PE.getD 0 dflt).a.hi = q11EdgeS005G036082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G036082PE.getD 0 dflt).a.hi = N3.frac (-1205711988641) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-29688258928032600000 : Int) * 1 < (0 : Int) * 135847807306954097321 := by decide +kernel
  have hBridge38 : q11EdgeS005G036082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-29688258928032600000 : Int) * (-1862652310273 : Int) * (4667695116933421450935169712128 : Int) = (864045376254420950510295309375 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) = N3.frac (864045376254420950510295309375) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-29688258928032600000 : Int) * (-931326155193 : Int) * (2333847558466710725467584856064 : Int) = (432022688153419641340051434375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) = N3.frac (432022688153419641340051434375) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (27169561461390819464200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-30651147873292488286509 : Int) * 1 < (0 : Int) * 27169561461390819464200 := by decide +kernel
  have hBridge52 : q11EdgeS005G036082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-30651147873292488286509 : Int) * (-1205711988641 : Int) * (29873248748373897285985086157619200 : Int) = (36956456456436843944173964961544269 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi) = N3.frac (36956456456436843944173964961544269) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-30651147873292488286509 : Int) * (-1205711988643 : Int) * (29873248748373897285985086157619200 : Int) = (36956456456498146239920549938117287 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo) = N3.frac (36956456456498146239920549938117287) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((864045376254420950510295309375 : Int) * 29873248748373897285985086157619200 + (36956456456436843944173964961544269 : Int) * 4667695116933421450935169712128) * (29873248748373897285985086157619200 : Int) = (42486346864465138027439854941544269 : Int) * 4667695116933421450935169712128 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) = N3.frac (42486346864465138027439854941544269) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((432022688153419641340051434375 : Int) * 29873248748373897285985086157619200 + (36956456456498146239920549938117287 : Int) * 2333847558466710725467584856064) * (29873248748373897285985086157619200 : Int) = (42486346864861917649073208298117287 : Int) * 2333847558466710725467584856064 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) = N3.frac (42486346864861917649073208298117287) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G036082P01.g.lo = N3.frac (638173849727) (1099511627776) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G036082P01.g.hi = N3.frac (638173849729) (1099511627776) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G036082P01.l.lo = N3.frac (-1343232268209) (2199023255552) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G036082P01.l.hi = N3.frac (-83952016763) (137438953472) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G036082P01.a.lo = N3.frac (-330381548151) (274877906944) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G036082P01.a.hi = N3.frac (-660763096301) (549755813888) := by simp only [q11EdgeS005G036082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G036082PE.getD 1 dflt).g.lo = q11EdgeS005G036082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G036082PE.getD 1 dflt).g.lo = N3.frac (638173849727) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G036082PE.getD 1 dflt).g.hi = q11EdgeS005G036082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G036082PE.getD 1 dflt).g.hi = N3.frac (638173849729) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G036082PE.getD 1 dflt).l.lo = q11EdgeS005G036082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G036082PE.getD 1 dflt).l.lo = N3.frac (-1343232268209) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G036082PE.getD 1 dflt).l.hi = q11EdgeS005G036082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G036082PE.getD 1 dflt).l.hi = N3.frac (-83952016763) (137438953472) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G036082PE.getD 1 dflt).a.lo = q11EdgeS005G036082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G036082PE.getD 1 dflt).a.lo = N3.frac (-330381548151) (274877906944) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G036082PE.getD 1 dflt).a.hi = q11EdgeS005G036082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G036082PE.getD 1 dflt).a.hi = N3.frac (-660763096301) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-29688258928032600000 : Int) * (-83952016763 : Int) * (291730944808338840683448107008 : Int) = (38943581424851206965788653125 : Int) * 135847807306954097321 * 137438953472 := by decide +kernel
  have hBridge95 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) = N3.frac (38943581424851206965788653125) (291730944808338840683448107008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-29688258928032600000 : Int) * (-1343232268209 : Int) * (4667695116933421450935169712128 : Int) = (623097302798083190498368959375 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) = N3.frac (623097302798083190498368959375) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-30651147873292488286509 : Int) * (-660763096301 : Int) * (14936624374186948642992543078809600 : Int) = (20253147373936555783598460846103209 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge105 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi) = N3.frac (20253147373936555783598460846103209) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-30651147873292488286509 : Int) * (-330381548151 : Int) * (7468312187093474321496271539404800 : Int) = (10126573686983603465735876667194859 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge110 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo) = N3.frac (10126573686983603465735876667194859) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (291730944808338840683448107008 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((38943581424851206965788653125 : Int) * 14936624374186948642992543078809600 + (20253147373936555783598460846103209 : Int) * 291730944808338840683448107008) * (14936624374186948642992543078809600 : Int) = (22247058742888937580246839886103209 : Int) * 291730944808338840683448107008 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) = N3.frac (22247058742888937580246839886103209) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((623097302798083190498368959375 : Int) * 7468312187093474321496271539404800 + (10126573686983603465735876667194859 : Int) * 4667695116933421450935169712128) * (7468312187093474321496271539404800 : Int) = (11123529371460536570533267002194859 : Int) * 4667695116933421450935169712128 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) = N3.frac (11123529371460536570533267002194859) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G036082P02.g.lo = N3.frac (22131445557) (34359738368) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G036082P02.g.hi = N3.frac (354103128913) (549755813888) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G036082P02.l.lo = N3.frac (-455150555111) (1099511627776) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G036082P02.l.hi = N3.frac (-227575277555) (549755813888) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G036082P02.a.lo = N3.frac (-1396552163647) (1099511627776) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G036082P02.a.hi = N3.frac (-1396552163645) (1099511627776) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G036082PE.getD 2 dflt).g.lo = q11EdgeS005G036082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G036082PE.getD 2 dflt).g.lo = N3.frac (22131445557) (34359738368) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G036082PE.getD 2 dflt).g.hi = q11EdgeS005G036082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G036082PE.getD 2 dflt).g.hi = N3.frac (354103128913) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G036082PE.getD 2 dflt).l.lo = q11EdgeS005G036082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G036082PE.getD 2 dflt).l.lo = N3.frac (-455150555111) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G036082PE.getD 2 dflt).l.hi = q11EdgeS005G036082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G036082PE.getD 2 dflt).l.hi = N3.frac (-227575277555) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G036082PE.getD 2 dflt).a.lo = q11EdgeS005G036082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G036082PE.getD 2 dflt).a.lo = N3.frac (-1396552163647) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G036082PE.getD 2 dflt).a.hi = q11EdgeS005G036082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G036082PE.getD 2 dflt).a.hi = N3.frac (-1396552163645) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-29688258928032600000 : Int) * (-227575277555 : Int) * (1166923779233355362733792428032 : Int) = (105567402588620714298254578125 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) = N3.frac (105567402588620714298254578125) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-29688258928032600000 : Int) * (-455150555111 : Int) * (2333847558466710725467584856064 : Int) = (211134805177705307642259665625 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) = N3.frac (211134805177705307642259665625) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-30651147873292488286509 : Int) * (-1396552163645 : Int) * (5974649749674779457197017231523840 : Int) = (8561185376129892965289992522753061 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi) = N3.frac (8561185376129892965289992522753061) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-30651147873292488286509 : Int) * (-1396552163647 : Int) * (29873248748373897285985086157619200 : Int) = (42805926880710767122196547590338323 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo) = N3.frac (42805926880710767122196547590338323) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((105567402588620714298254578125 : Int) * 5974649749674779457197017231523840 + (8561185376129892965289992522753061 : Int) * 1166923779233355362733792428032) * (5974649749674779457197017231523840 : Int) = (9101690477383631022497055962753061 : Int) * 1166923779233355362733792428032 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) = N3.frac (9101690477383631022497055962753061) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((211134805177705307642259665625 : Int) * 29873248748373897285985086157619200 + (42805926880710767122196547590338323 : Int) * 2333847558466710725467584856064) * (29873248748373897285985086157619200 : Int) = (45508452386985395060017471310338323 : Int) * 2333847558466710725467584856064 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) = N3.frac (45508452386985395060017471310338323) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G036082P03.g.lo = N3.frac (753318621871) (1099511627776) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G036082P03.g.hi = N3.frac (753318621873) (1099511627776) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G036082P03.l.lo = N3.frac (-135677475791) (549755813888) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G036082P03.l.hi = N3.frac (-271354951581) (1099511627776) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G036082P03.a.lo = N3.frac (-362166066201) (274877906944) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G036082P03.a.hi = N3.frac (-724332132401) (549755813888) := by simp only [q11EdgeS005G036082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G036082PE.getD 3 dflt).g.lo = q11EdgeS005G036082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G036082PE.getD 3 dflt).g.lo = N3.frac (753318621871) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G036082PE.getD 3 dflt).g.hi = q11EdgeS005G036082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G036082PE.getD 3 dflt).g.hi = N3.frac (753318621873) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G036082PE.getD 3 dflt).l.lo = q11EdgeS005G036082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G036082PE.getD 3 dflt).l.lo = N3.frac (-135677475791) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G036082PE.getD 3 dflt).l.hi = q11EdgeS005G036082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G036082PE.getD 3 dflt).l.hi = N3.frac (-271354951581) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G036082PE.getD 3 dflt).a.lo = q11EdgeS005G036082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G036082PE.getD 3 dflt).a.lo = N3.frac (-362166066201) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G036082PE.getD 3 dflt).a.hi = q11EdgeS005G036082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G036082PE.getD 3 dflt).a.hi = N3.frac (-724332132401) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-29688258928032600000 : Int) * (-271354951581 : Int) * (2333847558466710725467584856064 : Int) = (125875875999069955259211571875 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) = N3.frac (125875875999069955259211571875) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-29688258928032600000 : Int) * (-135677475791 : Int) * (1166923779233355362733792428032 : Int) = (62937937999766917152481040625 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge196 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) = N3.frac (62937937999766917152481040625) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-30651147873292488286509 : Int) * (-724332132401 : Int) * (14936624374186948642992543078809600 : Int) = (22201611299600324197342378610078109 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi) = N3.frac (22201611299600324197342378610078109) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-30651147873292488286509 : Int) * (-362166066201 : Int) * (7468312187093474321496271539404800 : Int) = (11100805649815487672607835549182309 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge206 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo) = N3.frac (11100805649815487672607835549182309) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((125875875999069955259211571875 : Int) * 14936624374186948642992543078809600 + (22201611299600324197342378610078109 : Int) * 2333847558466710725467584856064) * (14936624374186948642992543078809600 : Int) = (23007216905994371911001332670078109 : Int) * 2333847558466710725467584856064 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) = N3.frac (23007216905994371911001332670078109) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((62937937999766917152481040625 : Int) * 7468312187093474321496271539404800 + (11100805649815487672607835549182309 : Int) * 1166923779233355362733792428032) * (7468312187093474321496271539404800 : Int) = (11503608453013995942383714209182309 : Int) * 1166923779233355362733792428032 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) = N3.frac (11503608453013995942383714209182309) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G036082P04.g.lo = N3.frac (777075205789) (1099511627776) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G036082P04.g.hi = N3.frac (24283600181) (34359738368) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G036082P04.l.lo = N3.frac (-224721600117) (2199023255552) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G036082P04.l.hi = N3.frac (-112360800057) (1099511627776) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G036082P04.a.lo = N3.frac (-743405838713) (549755813888) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G036082P04.a.hi = N3.frac (-92925729839) (68719476736) := by simp only [q11EdgeS005G036082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G036082PE.getD 4 dflt).g.lo = q11EdgeS005G036082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G036082PE.getD 4 dflt).g.lo = N3.frac (777075205789) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G036082PE.getD 4 dflt).g.hi = q11EdgeS005G036082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G036082PE.getD 4 dflt).g.hi = N3.frac (24283600181) (34359738368) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G036082PE.getD 4 dflt).l.lo = q11EdgeS005G036082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G036082PE.getD 4 dflt).l.lo = N3.frac (-224721600117) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G036082PE.getD 4 dflt).l.hi = q11EdgeS005G036082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G036082PE.getD 4 dflt).l.hi = N3.frac (-112360800057) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G036082PE.getD 4 dflt).a.lo = q11EdgeS005G036082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G036082PE.getD 4 dflt).a.lo = N3.frac (-743405838713) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G036082PE.getD 4 dflt).a.hi = q11EdgeS005G036082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G036082PE.getD 4 dflt).a.hi = N3.frac (-92925729839) (68719476736) := hBridge233.trans hBridge222
  have hInt235 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-29688258928032600000 : Int) * (-112360800057 : Int) * (2333847558466710725467584856064 : Int) = (52121820710204939390279034375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) = N3.frac (52121820710204939390279034375) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-29688258928032600000 : Int) * (-224721600117 : Int) * (4667695116933421450935169712128 : Int) = (104243641421801515917809596875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) = N3.frac (104243641421801515917809596875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-30651147873292488286509 : Int) * (-92925729839 : Int) * (1867078046773368580374067884851200 : Int) = (2848280286528817169940207362442051 : Int) * 27169561461390819464200 * 68719476736 := by decide +kernel
  have hBridge249 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi) = N3.frac (2848280286528817169940207362442051) (1867078046773368580374067884851200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-30651147873292488286509 : Int) * (-743405838713 : Int) * (14936624374186948642992543078809600 : Int) = (22786242292261188507394951387822917 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo) = N3.frac (22786242292261188507394951387822917) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((52121820710204939390279034375 : Int) * 1867078046773368580374067884851200 + (2848280286528817169940207362442051 : Int) * 2333847558466710725467584856064) * (1867078046773368580374067884851200 : Int) = (2889977743096981121452430589942051 : Int) * 2333847558466710725467584856064 * 1867078046773368580374067884851200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) = N3.frac (2889977743096981121452430589942051) (1867078046773368580374067884851200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((104243641421801515917809596875 : Int) * 14936624374186948642992543078809600 + (22786242292261188507394951387822917 : Int) * 4667695116933421450935169712128) * (14936624374186948642992543078809600 : Int) = (23119821944810953358331942097822917 : Int) * 4667695116933421450935169712128 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) = N3.frac (23119821944810953358331942097822917) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G036082P05.g.lo = N3.frac (391103833883) (549755813888) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G036082P05.g.hi = N3.frac (97775958471) (137438953472) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G036082P05.l.lo = N3.frac (54817672117) (2199023255552) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G036082P05.l.hi = N3.frac (54817672119) (2199023255552) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G036082P05.a.lo = N3.frac (-1515880020493) (1099511627776) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G036082P05.a.hi = N3.frac (-1515880020491) (1099511627776) := by simp only [q11EdgeS005G036082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G036082PE.getD 5 dflt).g.lo = q11EdgeS005G036082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G036082PE.getD 5 dflt).g.lo = N3.frac (391103833883) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G036082PE.getD 5 dflt).g.hi = q11EdgeS005G036082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G036082PE.getD 5 dflt).g.hi = N3.frac (97775958471) (137438953472) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G036082PE.getD 5 dflt).l.lo = q11EdgeS005G036082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G036082PE.getD 5 dflt).l.lo = N3.frac (54817672117) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G036082PE.getD 5 dflt).l.hi = q11EdgeS005G036082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G036082PE.getD 5 dflt).l.hi = N3.frac (54817672119) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G036082PE.getD 5 dflt).a.lo = q11EdgeS005G036082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G036082PE.getD 5 dflt).a.lo = N3.frac (-1515880020493) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G036082PE.getD 5 dflt).a.hi = q11EdgeS005G036082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G036082PE.getD 5 dflt).a.hi = N3.frac (-1515880020491) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-29688258928032600000 : Int) * (54817672119 : Int) * (4667695116933421450935169712128 : Int) = (-25428769432826023195985615625 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) = N3.frac (-25428769432826023195985615625) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-29688258928032600000 : Int) * (54817672117 : Int) * (4667695116933421450935169712128 : Int) = (-25428769431898265104484596875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) = N3.frac (-25428769431898265104484596875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-30651147873292488286509 : Int) * (-1515880020491 : Int) * (29873248748373897285985086157619200 : Int) = (46463462666239288215389640398855919 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi) = N3.frac (46463462666239288215389640398855919) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-30651147873292488286509 : Int) * (-1515880020493 : Int) * (29873248748373897285985086157619200 : Int) = (46463462666300590511136225375428937 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo) = N3.frac (46463462666300590511136225375428937) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-25428769432826023195985615625 : Int) * 29873248748373897285985086157619200 + (46463462666239288215389640398855919 : Int) * 4667695116933421450935169712128) * (29873248748373897285985086157619200 : Int) = (46300718541869201666935332458855919 : Int) * 4667695116933421450935169712128 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) = N3.frac (46300718541869201666935332458855919) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-25428769431898265104484596875 : Int) * 29873248748373897285985086157619200 + (46463462666300590511136225375428937 : Int) * 4667695116933421450935169712128) * (29873248748373897285985086157619200 : Int) = (46300718541936441614467523955428937 : Int) * 4667695116933421450935169712128 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) = N3.frac (46300718541936441614467523955428937) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G036082P06.g.lo = N3.frac (385428275327) (549755813888) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G036082P06.g.hi = N3.frac (48178534417) (68719476736) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G036082P06.l.lo = N3.frac (303875924021) (2199023255552) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G036082P06.l.hi = N3.frac (303875924051) (2199023255552) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G036082P06.a.lo = N3.frac (-1538736323463) (1099511627776) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G036082P06.a.hi = N3.frac (-1538736323461) (1099511627776) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G036082PE.getD 6 dflt).g.lo = q11EdgeS005G036082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G036082PE.getD 6 dflt).g.lo = N3.frac (385428275327) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G036082PE.getD 6 dflt).g.hi = q11EdgeS005G036082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G036082PE.getD 6 dflt).g.hi = N3.frac (48178534417) (68719476736) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G036082PE.getD 6 dflt).l.lo = q11EdgeS005G036082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G036082PE.getD 6 dflt).l.lo = N3.frac (303875924021) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G036082PE.getD 6 dflt).l.hi = q11EdgeS005G036082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G036082PE.getD 6 dflt).l.hi = N3.frac (303875924051) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G036082PE.getD 6 dflt).a.lo = q11EdgeS005G036082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G036082PE.getD 6 dflt).a.lo = N3.frac (-1538736323463) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G036082PE.getD 6 dflt).a.hi = q11EdgeS005G036082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G036082PE.getD 6 dflt).a.hi = N3.frac (-1538736323461) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-29688258928032600000 : Int) * (303875924051 : Int) * (4667695116933421450935169712128 : Int) = (-140961673675332141132063478125 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) = N3.frac (-140961673675332141132063478125) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-29688258928032600000 : Int) * (303875924021 : Int) * (4667695116933421450935169712128 : Int) = (-140961673661415769759548196875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) = N3.frac (-140961673661415769759548196875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-30651147873292488286509 : Int) * (-1538736323461 : Int) * (29873248748373897285985086157619200 : Int) = (47164034588409532499091266266487649 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi) = N3.frac (47164034588409532499091266266487649) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-30651147873292488286509 : Int) * (-1538736323463 : Int) * (29873248748373897285985086157619200 : Int) = (47164034588470834794837851243060667 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo) = N3.frac (47164034588470834794837851243060667) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-140961673675332141132063478125 : Int) * 29873248748373897285985086157619200 + (47164034588409532499091266266487649 : Int) * 4667695116933421450935169712128) * (29873248748373897285985086157619200 : Int) = (46261879876887406795846060006487649 : Int) * 4667695116933421450935169712128 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) = N3.frac (46261879876887406795846060006487649) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-140961673661415769759548196875 : Int) * 29873248748373897285985086157619200 + (47164034588470834794837851243060667 : Int) * 4667695116933421450935169712128) * (29873248748373897285985086157619200 : Int) = (46261879877037773868376742783060667 : Int) * 4667695116933421450935169712128 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) = N3.frac (46261879877037773868376742783060667) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G036082P07.g.lo = N3.frac (744736090153) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G036082P07.g.hi = N3.frac (186184022539) (274877906944) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G036082P07.l.lo = N3.frac (528266163727) (2199023255552) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G036082P07.l.hi = N3.frac (264133081865) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G036082P07.a.lo = N3.frac (-1557164895187) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G036082P07.a.hi = N3.frac (-1557164895185) (1099511627776) := by simp only [q11EdgeS005G036082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G036082PE.getD 7 dflt).g.lo = q11EdgeS005G036082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G036082PE.getD 7 dflt).g.lo = N3.frac (744736090153) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G036082PE.getD 7 dflt).g.hi = q11EdgeS005G036082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G036082PE.getD 7 dflt).g.hi = N3.frac (186184022539) (274877906944) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G036082PE.getD 7 dflt).l.lo = q11EdgeS005G036082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G036082PE.getD 7 dflt).l.lo = N3.frac (528266163727) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G036082PE.getD 7 dflt).l.hi = q11EdgeS005G036082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G036082PE.getD 7 dflt).l.hi = N3.frac (264133081865) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G036082PE.getD 7 dflt).a.lo = q11EdgeS005G036082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G036082PE.getD 7 dflt).a.lo = N3.frac (-1557164895187) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G036082PE.getD 7 dflt).a.hi = q11EdgeS005G036082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G036082PE.getD 7 dflt).a.hi = N3.frac (-1557164895185) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-29688258928032600000 : Int) * (264133081865 : Int) * (2333847558466710725467584856064 : Int) = (-122525801966677373112324984375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) = N3.frac (-122525801966677373112324984375) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-29688258928032600000 : Int) * (528266163727 : Int) * (4667695116933421450935169712128 : Int) = (-245051603931963109087398440625 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) = N3.frac (-245051603931963109087398440625) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-30651147873292488286509 : Int) * (-1557164895185 : Int) * (5974649749674779457197017231523840 : Int) = (9545778293083086636701925446911833 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi) = N3.frac (9545778293083086636701925446911833) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-30651147873292488286509 : Int) * (-1557164895187 : Int) * (29873248748373897285985086157619200 : Int) = (47728891465476735479256212211132183 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo) = N3.frac (47728891465476735479256212211132183) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-122525801966677373112324984375 : Int) * 5974649749674779457197017231523840 + (9545778293083086636701925446911833 : Int) * 2333847558466710725467584856064) * (5974649749674779457197017231523840 : Int) = (9232112240048392561534373486911833 : Int) * 2333847558466710725467584856064 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) = N3.frac (9232112240048392561534373486911833) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-245051603931963109087398440625 : Int) * 29873248748373897285985086157619200 + (47728891465476735479256212211132183 : Int) * 4667695116933421450935169712128) * (29873248748373897285985086157619200 : Int) = (46160561200312171581096862191132183 : Int) * 4667695116933421450935169712128 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) = N3.frac (46160561200312171581096862191132183) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G036082P08.g.lo = N3.frac (352623042261) (549755813888) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G036082P08.g.hi = N3.frac (705246084525) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G036082P08.l.lo = N3.frac (91541011977) (274877906944) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G036082P08.l.hi = N3.frac (366164047909) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G036082P08.a.lo = N3.frac (-1572330797971) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G036082P08.a.hi = N3.frac (-1572330797969) (1099511627776) := by simp only [q11EdgeS005G036082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G036082PE.getD 8 dflt).g.lo = q11EdgeS005G036082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G036082PE.getD 8 dflt).g.lo = N3.frac (352623042261) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G036082PE.getD 8 dflt).g.hi = q11EdgeS005G036082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G036082PE.getD 8 dflt).g.hi = N3.frac (705246084525) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G036082PE.getD 8 dflt).l.lo = q11EdgeS005G036082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G036082PE.getD 8 dflt).l.lo = N3.frac (91541011977) (274877906944) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G036082PE.getD 8 dflt).l.hi = q11EdgeS005G036082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G036082PE.getD 8 dflt).l.hi = N3.frac (366164047909) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G036082PE.getD 8 dflt).a.lo = q11EdgeS005G036082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G036082PE.getD 8 dflt).a.lo = N3.frac (-1572330797971) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G036082PE.getD 8 dflt).a.hi = q11EdgeS005G036082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G036082PE.getD 8 dflt).a.hi = N3.frac (-1572330797969) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-29688258928032600000 : Int) * (366164047909 : Int) * (2333847558466710725467584856064 : Int) = (-169855829132170717648653646875 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) = N3.frac (-169855829132170717648653646875) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-29688258928032600000 : Int) * (91541011977 : Int) * (583461889616677681366896214016 : Int) = (-42463957282926709650725784375 : Int) * 135847807306954097321 * 274877906944 := by decide +kernel
  have hBridge436 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) = N3.frac (-42463957282926709650725784375) (583461889616677681366896214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-30651147873292488286509 : Int) * (-1572330797969 : Int) * (29873248748373897285985086157619200 : Int) = (48193743794279795410860281467300221 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi) = N3.frac (48193743794279795410860281467300221) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-30651147873292488286509 : Int) * (-1572330797971 : Int) * (29873248748373897285985086157619200 : Int) = (48193743794341097706606866443873239 : Int) * 27169561461390819464200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo) = N3.frac (48193743794341097706606866443873239) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-169855829132170717648653646875 : Int) * 29873248748373897285985086157619200 + (48193743794279795410860281467300221 : Int) * 2333847558466710725467584856064) * (29873248748373897285985086157619200 : Int) = (46019589181388010224957514787300221 : Int) * 2333847558466710725467584856064 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi)) = N3.frac (46019589181388010224957514787300221) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (583461889616677681366896214016 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-42463957282926709650725784375 : Int) * 29873248748373897285985086157619200 + (48193743794341097706606866443873239 : Int) * 583461889616677681366896214016) * (29873248748373897285985086157619200 : Int) = (46019589181455250172489706283873239 : Int) * 583461889616677681366896214016 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo)) = N3.frac (46019589181455250172489706283873239) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G036082F00.g.lo = N3.frac (-526430498469) (1099511627776) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G036082F00.g.hi = N3.frac (-131607624577) (274877906944) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G036082F00.l.lo = N3.frac (-1921459205923) (2199023255552) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G036082F00.l.hi = N3.frac (-480364801265) (549755813888) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G036082F00.a.lo = N3.frac (595180476965) (549755813888) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G036082F00.a.hi = N3.frac (297590238483) (274877906944) := by simp only [q11EdgeS005G036082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G036082FE.getD 0 dflt).g.lo = q11EdgeS005G036082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G036082FE.getD 0 dflt).g.lo = N3.frac (-526430498469) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G036082FE.getD 0 dflt).g.hi = q11EdgeS005G036082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G036082FE.getD 0 dflt).g.hi = N3.frac (-131607624577) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G036082FE.getD 0 dflt).l.lo = q11EdgeS005G036082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G036082FE.getD 0 dflt).l.lo = N3.frac (-1921459205923) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G036082FE.getD 0 dflt).l.hi = q11EdgeS005G036082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G036082FE.getD 0 dflt).l.hi = N3.frac (-480364801265) (549755813888) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G036082FE.getD 0 dflt).a.lo = q11EdgeS005G036082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G036082FE.getD 0 dflt).a.lo = N3.frac (595180476965) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G036082FE.getD 0 dflt).a.hi = q11EdgeS005G036082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G036082FE.getD 0 dflt).a.hi = N3.frac (297590238483) (274877906944) := hBridge473.trans hBridge462
  have hInt475 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-29688258928032600000 : Int) * (-480364801265 : Int) * (1166923779233355362733792428032 : Int) = (222831165622941278694394359375 : Int) * 135847807306954097321 * 549755813888 := by decide +kernel
  have hBridge479 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) = N3.frac (222831165622941278694394359375) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-29688258928032600000 : Int) * (-1921459205923 : Int) * (4667695116933421450935169712128 : Int) = (891324662892092731260267028125 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) = N3.frac (891324662892092731260267028125) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-30651147873292488286509 : Int) * (297590238483 : Int) * (7468312187093474321496271539404800 : Int) = (-9121482405390809855594697341525847 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge489 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi) = N3.frac (-9121482405390809855594697341525847) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-30651147873292488286509 : Int) * (595180476965 : Int) * (2987324874837389728598508615761920 : Int) = (-3648592962150193712663220438953037 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo) = N3.frac (-3648592962150193712663220438953037) (2987324874837389728598508615761920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((222831165622941278694394359375 : Int) * 7468312187093474321496271539404800 + (-9121482405390809855594697341525847 : Int) * 1166923779233355362733792428032) * (7468312187093474321496271539404800 : Int) = (-7695362945403985671950573441525847 : Int) * 1166923779233355362733792428032 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) = N3.frac (-7695362945403985671950573441525847) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((891324662892092731260267028125 : Int) * 2987324874837389728598508615761920 + (-3648592962150193712663220438953037 : Int) * 4667695116933421450935169712128) * (2987324874837389728598508615761920 : Int) = (-3078145177899254364656649540953037 : Int) * 4667695116933421450935169712128 * 2987324874837389728598508615761920 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) = N3.frac (-3078145177899254364656649540953037) (2987324874837389728598508615761920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G036082F01.g.lo = N3.frac (-709854919443) (1099511627776) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G036082F01.g.hi = N3.frac (-709854919439) (1099511627776) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G036082F01.l.lo = N3.frac (356162564721) (1099511627776) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G036082F01.l.hi = N3.frac (712325129445) (2199023255552) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G036082F01.a.lo = N3.frac (392726730127) (274877906944) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G036082F01.a.hi = N3.frac (785453460255) (549755813888) := by simp only [q11EdgeS005G036082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G036082FE.getD 1 dflt).g.lo = q11EdgeS005G036082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G036082FE.getD 1 dflt).g.lo = N3.frac (-709854919443) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G036082FE.getD 1 dflt).g.hi = q11EdgeS005G036082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G036082FE.getD 1 dflt).g.hi = N3.frac (-709854919439) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G036082FE.getD 1 dflt).l.lo = q11EdgeS005G036082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G036082FE.getD 1 dflt).l.lo = N3.frac (356162564721) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G036082FE.getD 1 dflt).l.hi = q11EdgeS005G036082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G036082FE.getD 1 dflt).l.hi = N3.frac (712325129445) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G036082FE.getD 1 dflt).a.lo = q11EdgeS005G036082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G036082FE.getD 1 dflt).a.lo = N3.frac (392726730127) (274877906944) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G036082FE.getD 1 dflt).a.hi = q11EdgeS005G036082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G036082FE.getD 1 dflt).a.hi = N3.frac (785453460255) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-29688258928032600000 : Int) * (712325129445 : Int) * (4667695116933421450935169712128 : Int) = (-330432701311054667721561046875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) = N3.frac (-330432701311054667721561046875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-29688258928032600000 : Int) * (356162564721 : Int) * (2333847558466710725467584856064 : Int) = (-165216350654831515292154759375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) = N3.frac (-165216350654831515292154759375) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-30651147873292488286509 : Int) * (785453460255 : Int) * (2987324874837389728598508615761920 : Int) = (-4815010031573053844867509976839959 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi) = N3.frac (-4815010031573053844867509976839959) (2987324874837389728598508615761920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-30651147873292488286509 : Int) * (392726730127 : Int) * (7468312187093474321496271539404800 : Int) = (-12037525078917309038232128697956643 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge542 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo) = N3.frac (-12037525078917309038232128697956643) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-330432701311054667721561046875 : Int) * 2987324874837389728598508615761920 + (-4815010031573053844867509976839959 : Int) * 4667695116933421450935169712128) * (2987324874837389728598508615761920 : Int) = (-5026486960412128832209309046839959 : Int) * 4667695116933421450935169712128 * 2987324874837389728598508615761920 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) = N3.frac (-5026486960412128832209309046839959) (2987324874837389728598508615761920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-165216350654831515292154759375 : Int) * 7468312187093474321496271539404800 + (-12037525078917309038232128697956643 : Int) * 2333847558466710725467584856064) * (7468312187093474321496271539404800 : Int) = (-12566217401012769887167023927956643 : Int) * 2333847558466710725467584856064 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) = N3.frac (-12566217401012769887167023927956643) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G036082F02.g.lo = N3.frac (-14698076769) (549755813888) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G036082F02.g.hi = N3.frac (-14698076451) (549755813888) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G036082F02.l.lo = N3.frac (1903717985405) (2199023255552) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G036082F02.l.hi = N3.frac (1903717985941) (2199023255552) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G036082F02.a.lo = N3.frac (818223602781) (549755813888) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G036082F02.a.hi = N3.frac (409111801391) (274877906944) := by simp only [q11EdgeS005G036082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G036082FE.getD 2 dflt).g.lo = q11EdgeS005G036082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G036082FE.getD 2 dflt).g.lo = N3.frac (-14698076769) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G036082FE.getD 2 dflt).g.hi = q11EdgeS005G036082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G036082FE.getD 2 dflt).g.hi = N3.frac (-14698076451) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G036082FE.getD 2 dflt).l.lo = q11EdgeS005G036082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G036082FE.getD 2 dflt).l.lo = N3.frac (1903717985405) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G036082FE.getD 2 dflt).l.hi = q11EdgeS005G036082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G036082FE.getD 2 dflt).l.hi = N3.frac (1903717985941) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G036082FE.getD 2 dflt).a.lo = q11EdgeS005G036082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G036082FE.getD 2 dflt).a.lo = N3.frac (818223602781) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G036082FE.getD 2 dflt).a.hi = q11EdgeS005G036082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G036082FE.getD 2 dflt).a.hi = N3.frac (409111801391) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-29688258928032600000 : Int) * (1903717985941 : Int) * (4667695116933421450935169712128 : Int) = (-883094882696392702149838696875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) = N3.frac (-883094882696392702149838696875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-29688258928032600000 : Int) * (1903717985405 : Int) * (4667695116933421450935169712128 : Int) = (-883094882447753533627565671875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) = N3.frac (-883094882447753533627565671875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-30651147873292488286509 : Int) * (409111801391 : Int) * (7468312187093474321496271539404800 : Int) = (-12539746321144608501122463912734019 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi) = N3.frac (-12539746321144608501122463912734019) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-30651147873292488286509 : Int) * (818223602781 : Int) * (14936624374186948642992543078809600 : Int) = (-25079492642258565854371635337181529 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo) = N3.frac (-25079492642258565854371635337181529) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-883094882696392702149838696875 : Int) * 7468312187093474321496271539404800 + (-12539746321144608501122463912734019 : Int) * 4667695116933421450935169712128) * (7468312187093474321496271539404800 : Int) = (-13952698133458836824562205827734019 : Int) * 4667695116933421450935169712128 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) = N3.frac (-13952698133458836824562205827734019) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-883094882447753533627565671875 : Int) * 14936624374186948642992543078809600 + (-25079492642258565854371635337181529 : Int) * 4667695116933421450935169712128) * (14936624374186948642992543078809600 : Int) = (-27905396266091377161979845487181529 : Int) * 4667695116933421450935169712128 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) = N3.frac (-27905396266091377161979845487181529) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G036082F03.g.lo = N3.frac (1126318039739) (1099511627776) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G036082F03.g.hi = N3.frac (35197438763) (34359738368) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G036082F03.l.lo = N3.frac (1337213507245) (1099511627776) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G036082F03.l.hi = N3.frac (2674427014891) (2199023255552) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G036082F03.a.lo = N3.frac (831643845683) (549755813888) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G036082F03.a.hi = N3.frac (207910961421) (137438953472) := by simp only [q11EdgeS005G036082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G036082FE.getD 3 dflt).g.lo = q11EdgeS005G036082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G036082FE.getD 3 dflt).g.lo = N3.frac (1126318039739) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G036082FE.getD 3 dflt).g.hi = q11EdgeS005G036082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G036082FE.getD 3 dflt).g.hi = N3.frac (35197438763) (34359738368) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G036082FE.getD 3 dflt).l.lo = q11EdgeS005G036082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G036082FE.getD 3 dflt).l.lo = N3.frac (1337213507245) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G036082FE.getD 3 dflt).l.hi = q11EdgeS005G036082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G036082FE.getD 3 dflt).l.hi = N3.frac (2674427014891) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G036082FE.getD 3 dflt).a.lo = q11EdgeS005G036082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G036082FE.getD 3 dflt).a.lo = N3.frac (831643845683) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G036082FE.getD 3 dflt).a.hi = q11EdgeS005G036082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G036082FE.getD 3 dflt).a.hi = N3.frac (207910961421) (137438953472) := hBridge617.trans hBridge606
  have hInt619 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-29688258928032600000 : Int) * (2674427014891 : Int) * (4667695116933421450935169712128 : Int) = (-1240610651597020406523960103125 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) = N3.frac (-1240610651597020406523960103125) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-29688258928032600000 : Int) * (1337213507245 : Int) * (2333847558466710725467584856064 : Int) = (-620305325705502454589002921875 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge628 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) = N3.frac (-620305325705502454589002921875) (2333847558466710725467584856064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-30651147873292488286509 : Int) * (207910961421 : Int) * (3734156093546737160748135769702400 : Int) = (-6372709622993480728385467093769289 : Int) * 27169561461390819464200 * 137438953472 := by decide +kernel
  have hBridge633 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi) = N3.frac (-6372709622993480728385467093769289) (3734156093546737160748135769702400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-30651147873292488286509 : Int) * (831643845683 : Int) * (14936624374186948642992543078809600 : Int) = (-25490838491943271765668575886790647 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo) = N3.frac (-25490838491943271765668575886790647) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-1240610651597020406523960103125 : Int) * 3734156093546737160748135769702400 + (-6372709622993480728385467093769289 : Int) * 4667695116933421450935169712128) * (3734156093546737160748135769702400 : Int) = (-7365198144271097053604635176269289 : Int) * 4667695116933421450935169712128 * 3734156093546737160748135769702400 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) = N3.frac (-7365198144271097053604635176269289) (3734156093546737160748135769702400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (2333847558466710725467584856064 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-620305325705502454589002921875 : Int) * 14936624374186948642992543078809600 + (-25490838491943271765668575886790647 : Int) * 2333847558466710725467584856064) * (14936624374186948642992543078809600 : Int) = (-29460792576458487475038194586790647 : Int) * 2333847558466710725467584856064 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) = N3.frac (-29460792576458487475038194586790647) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G036082F04.g.lo = N3.frac (1306098929963) (549755813888) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G036082F04.g.hi = N3.frac (653049464983) (274877906944) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G036082F04.l.lo = N3.frac (3244548798523) (2199023255552) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G036082F04.l.hi = N3.frac (3244548798525) (2199023255552) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G036082F04.a.lo = N3.frac (838937137409) (549755813888) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G036082F04.a.hi = N3.frac (419468568705) (274877906944) := by simp only [q11EdgeS005G036082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G036082FE.getD 4 dflt).g.lo = q11EdgeS005G036082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G036082FE.getD 4 dflt).g.lo = N3.frac (1306098929963) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G036082FE.getD 4 dflt).g.hi = q11EdgeS005G036082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G036082FE.getD 4 dflt).g.hi = N3.frac (653049464983) (274877906944) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G036082FE.getD 4 dflt).l.lo = q11EdgeS005G036082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G036082FE.getD 4 dflt).l.lo = N3.frac (3244548798523) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G036082FE.getD 4 dflt).l.hi = q11EdgeS005G036082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G036082FE.getD 4 dflt).l.hi = N3.frac (3244548798525) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G036082FE.getD 4 dflt).a.lo = q11EdgeS005G036082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G036082FE.getD 4 dflt).a.lo = N3.frac (838937137409) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G036082FE.getD 4 dflt).a.hi = q11EdgeS005G036082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G036082FE.getD 4 dflt).a.hi = N3.frac (419468568705) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-29688258928032600000 : Int) * (3244548798525 : Int) * (4667695116933421450935169712128 : Int) = (-1505078200550738699562998671875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) = N3.frac (-1505078200550738699562998671875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-29688258928032600000 : Int) * (3244548798523 : Int) * (4667695116933421450935169712128 : Int) = (-1505078200549810941471497653125 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) = N3.frac (-1505078200549810941471497653125) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-30651147873292488286509 : Int) * (419468568705 : Int) * (1493662437418694864299254307880960 : Int) = (-2571438625515060951473981638220169 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge681 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi) = N3.frac (-2571438625515060951473981638220169) (1493662437418694864299254307880960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-30651147873292488286509 : Int) * (838937137409 : Int) * (14936624374186948642992543078809600 : Int) = (-25714386255119958366866523893915181 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo) = N3.frac (-25714386255119958366866523893915181) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-1505078200550738699562998671875 : Int) * 1493662437418694864299254307880960 + (-2571438625515060951473981638220169 : Int) * 4667695116933421450935169712128) * (1493662437418694864299254307880960 : Int) = (-3053063649691297335334141213220169 : Int) * 4667695116933421450935169712128 * 1493662437418694864299254307880960 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) = N3.frac (-3053063649691297335334141213220169) (1493662437418694864299254307880960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-1505078200549810941471497653125 : Int) * 14936624374186948642992543078809600 + (-25714386255119958366866523893915181 : Int) * 4667695116933421450935169712128) * (14936624374186948642992543078809600 : Int) = (-30530636496879353379575316383915181 : Int) * 4667695116933421450935169712128 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) = N3.frac (-30530636496879353379575316383915181) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G036082E0.g.lo = N3.frac (56490541093) (274877906944) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G036082E0.g.hi = N3.frac (112981082187) (549755813888) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G036082E0.l.lo = N3.frac (-3177525385517) (2199023255552) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G036082E0.l.hi = N3.frac (-3177525385515) (2199023255552) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G036082E0.a.lo = N3.frac (-324964324763) (549755813888) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G036082E0.a.hi = N3.frac (-162482162381) (274877906944) := by simp only [q11EdgeS005G036082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-29688258928032600000 : Int) * (-3177525385515 : Int) * (4667695116933421450935169712128 : Int) = (1473987443680717624304496703125 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) = N3.frac (1473987443680717624304496703125) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-29688258928032600000 : Int) * (-3177525385517 : Int) * (4667695116933421450935169712128 : Int) = (1473987443681645382395997721875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) = N3.frac (1473987443681645382395997721875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-30651147873292488286509 : Int) * (-162482162381 : Int) * (7468312187093474321496271539404800 : Int) = (4980264785912352894876095789617929 : Int) * 27169561461390819464200 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi) = N3.frac (4980264785912352894876095789617929) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-30651147873292488286509 : Int) * (-324964324763 : Int) * (14936624374186948642992543078809600 : Int) = (9960529571855356937625484067522367 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo) = N3.frac (9960529571855356937625484067522367) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((1473987443680717624304496703125 : Int) * 7468312187093474321496271539404800 + (4980264785912352894876095789617929 : Int) * 4667695116933421450935169712128) * (7468312187093474321496271539404800 : Int) = (7338644695801501093763290514617929 : Int) * 4667695116933421450935169712128 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) = N3.frac (7338644695801501093763290514617929) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((1473987443681645382395997721875 : Int) * 14936624374186948642992543078809600 + (9960529571855356937625484067522367 : Int) * 4667695116933421450935169712128) * (14936624374186948642992543078809600 : Int) = (14677289391636622161292676777522367 : Int) * 4667695116933421450935169712128 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) = N3.frac (14677289391636622161292676777522367) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G036082E2.g.lo = N3.frac (241790315691) (1099511627776) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G036082E2.g.hi = N3.frac (120895157847) (549755813888) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G036082E2.l.lo = N3.frac (1673390037379) (2199023255552) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G036082E2.l.hi = N3.frac (1673390037381) (2199023255552) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G036082E2.a.lo = N3.frac (-203301175095) (137438953472) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G036082E2.a.hi = N3.frac (-813204700379) (549755813888) := by simp only [q11EdgeS005G036082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-29688258928032600000 : Int) * (1673390037381 : Int) * (4667695116933421450935169712128 : Int) = (-776250573708707492231040946875 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) = N3.frac (-776250573708707492231040946875) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-29688258928032600000 : Int) * (1673390037379 : Int) * (4667695116933421450935169712128 : Int) = (-776250573707779734139539928125 : Int) * 135847807306954097321 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) = N3.frac (-776250573707779734139539928125) (4667695116933421450935169712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-30651147873292488286509 : Int) * (-813204700379 : Int) * (14936624374186948642992543078809600 : Int) = (24925657522573240993261918452886911 : Int) * 27169561461390819464200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi) = N3.frac (24925657522573240993261918452886911) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (746831218709347432149627153940480 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-30651147873292488286509 : Int) * (-203301175095 : Int) * (746831218709347432149627153940480 : Int) = (1246282876130194607056760547058671 : Int) * 27169561461390819464200 * 137438953472 := by decide +kernel
  have hBridge758 : (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo) = N3.frac (1246282876130194607056760547058671) (746831218709347432149627153940480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-776250573708707492231040946875 : Int) * 14936624374186948642992543078809600 + (24925657522573240993261918452886911 : Int) * 4667695116933421450935169712128) * (14936624374186948642992543078809600 : Int) = (22441655686705377018122587422886911 : Int) * 4667695116933421450935169712128 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)) = N3.frac (22441655686705377018122587422886911) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (4667695116933421450935169712128 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (746831218709347432149627153940480 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (746831218709347432149627153940480 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-776250573707779734139539928125 : Int) * 746831218709347432149627153940480 + (1246282876130194607056760547058671 : Int) * 4667695116933421450935169712128) * (746831218709347432149627153940480 : Int) = (1122082784336949849594434158558671 : Int) * 4667695116933421450935169712128 * 746831218709347432149627153940480 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)) = N3.frac (1122082784336949849594434158558671) (746831218709347432149627153940480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((42486346864465138027439854941544269 : Int) * 7468312187093474321496271539404800 - (11123529371460536570533267002194859 : Int) * 29873248748373897285985086157619200) * (29873248748373897285985086157619200 : Int) = (-2007770621377008254693213067235167 : Int) * 29873248748373897285985086157619200 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))) = N3.frac (-2007770621377008254693213067235167) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((42486346864861917649073208298117287 : Int) * 14936624374186948642992543078809600 - (22247058742888937580246839886103209 : Int) * 29873248748373897285985086157619200) * (29873248748373897285985086157619200 : Int) = (-2007770620915957511420471474089131 : Int) * 29873248748373897285985086157619200 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))) = N3.frac (-2007770620915957511420471474089131) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-2007770621377008254693213067235167 : Int) * (933539023386684290187033942425600000000000000 : Int) = (-4684798116546352594284163823548723 : Int) * 93750000000 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)))) = N3.frac (-4684798116546352594284163823548723) (933539023386684290187033942425600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-2007770620915957511420471474089131 : Int) * (933539023386684290187033942425600000000000000 : Int) = (-4684798115470567526647766772874639 : Int) * 93750000000 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)))) = N3.frac (-4684798115470567526647766772874639) (933539023386684290187033942425600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 933539023386684290187033942425600000000000000 + (-4684798116546352594284163823548723 : Int) * 1) * (933539023386684290187033942425600000000000000 : Int) = (-4684798116546352594284163823548723 : Int) * 1 * 933539023386684290187033942425600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) = N3.frac (-4684798116546352594284163823548723) (933539023386684290187033942425600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 933539023386684290187033942425600000000000000 + (-4684798115470567526647766772874639 : Int) * 1) * (933539023386684290187033942425600000000000000 : Int) = (-4684798115470567526647766772874639 : Int) * 1 * 933539023386684290187033942425600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) = N3.frac (-4684798115470567526647766772874639) (933539023386684290187033942425600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((22247058742888937580246839886103209 : Int) * 29873248748373897285985086157619200 - (45508452386985395060017471310338323 : Int) * 14936624374186948642992543078809600) * (5974649749674779457197017231523840 : Int) = (-202866980241503979904758307626381 : Int) * 14936624374186948642992543078809600 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))) = N3.frac (-202866980241503979904758307626381) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((11123529371460536570533267002194859 : Int) * 5974649749674779457197017231523840 - (9101690477383631022497055962753061 : Int) * 7468312187093474321496271539404800) * (29873248748373897285985086157619200 : Int) = (-1014334901076008830352211804985869 : Int) * 7468312187093474321496271539404800 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))) = N3.frac (-1014334901076008830352211804985869) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-202866980241503979904758307626381 : Int) * (1 : Int) = (0 : Int) * 1 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1014334901076008830352211804985869 : Int) * (1 : Int) = (0 : Int) * 1 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-4684798116546352594284163823548723 : Int) * 1 + (0 : Int) * 933539023386684290187033942425600000000000000) * (933539023386684290187033942425600000000000000 : Int) = (-4684798116546352594284163823548723 : Int) * 933539023386684290187033942425600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) = N3.frac (-4684798116546352594284163823548723) (933539023386684290187033942425600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-4684798115470567526647766772874639 : Int) * 1 + (0 : Int) * 933539023386684290187033942425600000000000000) * (933539023386684290187033942425600000000000000 : Int) = (-4684798115470567526647766772874639 : Int) * 933539023386684290187033942425600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) = N3.frac (-4684798115470567526647766772874639) (933539023386684290187033942425600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((9101690477383631022497055962753061 : Int) * 7468312187093474321496271539404800 - (11503608453013995942383714209182309 : Int) * 5974649749674779457197017231523840) * (29873248748373897285985086157619200 : Int) = (-505981425137828657049577022963931 : Int) * 5974649749674779457197017231523840 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))) = N3.frac (-505981425137828657049577022963931) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((45508452386985395060017471310338323 : Int) * 14936624374186948642992543078809600 - (23007216905994371911001332670078109 : Int) * 29873248748373897285985086157619200) * (5974649749674779457197017231523840 : Int) = (-101196285000669752397038805963579 : Int) * 29873248748373897285985086157619200 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))) = N3.frac (-101196285000669752397038805963579) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (149366243741869486429925430788096000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-505981425137828657049577022963931 : Int) * (149366243741869486429925430788096000000000000 : Int) = (-726607247179377008092625101212011911520181 : Int) * 15000000000 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)))) = N3.frac (-726607247179377008092625101212011911520181) (149366243741869486429925430788096000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (29873248748373897285985086157619200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-101196285000669752397038805963579 : Int) * (29873248748373897285985086157619200000000000 : Int) = (-145321449397251823163214872885116126719829 : Int) * 15000000000 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)))) = N3.frac (-145321449397251823163214872885116126719829) (29873248748373897285985086157619200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (149366243741869486429925430788096000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-4684798116546352594284163823548723 : Int) * 149366243741869486429925430788096000000000000 + (-726607247179377008092625101212011911520181 : Int) * 933539023386684290187033942425600000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-18165181198223617668501037907436953082199417 : Int) * 933539023386684290187033942425600000000000000 * 149366243741869486429925430788096000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) = N3.frac (-18165181198223617668501037907436953082199417) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (933539023386684290187033942425600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (29873248748373897285985086157619200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-4684798115470567526647766772874639 : Int) * 29873248748373897285985086157619200000000000 + (-145321449397251823163214872885116126719829 : Int) * 933539023386684290187033942425600000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-18165181193395670357284129217230582931477181 : Int) * 933539023386684290187033942425600000000000000 * 29873248748373897285985086157619200000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) = N3.frac (-18165181193395670357284129217230582931477181) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((23007216905994371911001332670078109 : Int) * 14936624374186948642992543078809600 - (23119821944810953358331942097822917 : Int) * 14936624374186948642992543078809600) * (1867078046773368580374067884851200 : Int) = (-14075629852072680916326178468101 : Int) * 14936624374186948642992543078809600 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))) = N3.frac (-14075629852072680916326178468101) (1867078046773368580374067884851200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((11503608453013995942383714209182309 : Int) * 1867078046773368580374067884851200 - (2889977743096981121452430589942051 : Int) * 7468312187093474321496271539404800) * (1493662437418694864299254307880960 : Int) = (-11260503874785708685201630117179 : Int) * 7468312187093474321496271539404800 * 1867078046773368580374067884851200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))) = N3.frac (-11260503874785708685201630117179) (1493662437418694864299254307880960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (233384755846671072546758485606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-14075629852072680916326178468101 : Int) * (233384755846671072546758485606400000000000000 : Int) = (-970932886512825628543104679484938658053143 : Int) * 375000000000 * 1867078046773368580374067884851200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)))) = N3.frac (-970932886512825628543104679484938658053143) (233384755846671072546758485606400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (186707804677336858037406788485120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-11260503874785708685201630117179 : Int) * (186707804677336858037406788485120000000000000 : Int) = (-776746308736201846884514615436334371657897 : Int) * 375000000000 * 1493662437418694864299254307880960 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)))) = N3.frac (-776746308736201846884514615436334371657897) (186707804677336858037406788485120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (233384755846671072546758485606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-18165181198223617668501037907436953082199417 : Int) * 233384755846671072546758485606400000000000000 + (-970932886512825628543104679484938658053143 : Int) * 3734156093546737160748135769702400000000000000) * (746831218709347432149627153940480000000000000 : Int) = (-6740021476485765545038142555839194322209941 : Int) * 3734156093546737160748135769702400000000000000 * 233384755846671072546758485606400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) = N3.frac (-6740021476485765545038142555839194322209941) (746831218709347432149627153940480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (186707804677336858037406788485120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-18165181193395670357284129217230582931477181 : Int) * 186707804677336858037406788485120000000000000 + (-776746308736201846884514615436334371657897 : Int) * 3734156093546737160748135769702400000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-33700107368119707294974421525957270364635121 : Int) * 3734156093546737160748135769702400000000000000 * 186707804677336858037406788485120000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) = N3.frac (-33700107368119707294974421525957270364635121) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((2889977743096981121452430589942051 : Int) * 29873248748373897285985086157619200 - (46300718541936441614467523955428937 : Int) * 1867078046773368580374067884851200) * (29873248748373897285985086157619200 : Int) = (-61074652384743671228634516356121 : Int) * 1867078046773368580374067884851200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))) = N3.frac (-61074652384743671228634516356121) (29873248748373897285985086157619200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((23119821944810953358331942097822917 : Int) * 29873248748373897285985086157619200 - (46300718541869201666935332458855919 : Int) * 14936624374186948642992543078809600) * (5974649749674779457197017231523840 : Int) = (-12214930449458990054289652642017 : Int) * 14936624374186948642992543078809600 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))) = N3.frac (-12214930449458990054289652642017) (5974649749674779457197017231523840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (74683121870934743214962715394048000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-61074652384743671228634516356121 : Int) * (74683121870934743214962715394048000000000000 : Int) = (-106210527268946570851650355620610335038759 : Int) * 7500000000 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)))) = N3.frac (-106210527268946570851650355620610335038759) (74683121870934743214962715394048000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (14936624374186948642992543078809600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-12214930449458990054289652642017 : Int) * (14936624374186948642992543078809600000000000 : Int) = (-21242105405983880802192766438337079259743 : Int) * 7500000000 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)))) = N3.frac (-21242105405983880802192766438337079259743) (14936624374186948642992543078809600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (74683121870934743214962715394048000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-6740021476485765545038142555839194322209941 : Int) * 74683121870934743214962715394048000000000000 + (-106210527268946570851650355620610335038759 : Int) * 746831218709347432149627153940480000000000000) * (746831218709347432149627153940480000000000000 : Int) = (-7802126749175231253554646112045297672597531 : Int) * 746831218709347432149627153940480000000000000 * 74683121870934743214962715394048000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) = N3.frac (-7802126749175231253554646112045297672597531) (746831218709347432149627153940480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (14936624374186948642992543078809600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-33700107368119707294974421525957270364635121 : Int) * 14936624374186948642992543078809600000000000 + (-21242105405983880802192766438337079259743 : Int) * 3734156093546737160748135769702400000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-39010633719615677495522613135541540179570871 : Int) * 3734156093546737160748135769702400000000000000 * 14936624374186948642992543078809600000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) = N3.frac (-39010633719615677495522613135541540179570871) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((46300718541869201666935332458855919 : Int) * 29873248748373897285985086157619200 - (46261879877037773868376742783060667 : Int) * 29873248748373897285985086157619200) * (7468312187093474321496271539404800 : Int) = (9709666207856949639647418948813 : Int) * 29873248748373897285985086157619200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))) = N3.frac (9709666207856949639647418948813) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((46300718541936441614467523955428937 : Int) * 29873248748373897285985086157619200 - (46261879876887406795846060006487649 : Int) * 29873248748373897285985086157619200) * (3734156093546737160748135769702400 : Int) = (4854833131129352327682993617661 : Int) * 29873248748373897285985086157619200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))) = N3.frac (4854833131129352327682993617661) (3734156093546737160748135769702400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (233384755846671072546758485606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (9709666207856949639647418948813 : Int) * (233384755846671072546758485606400000000000000 : Int) = (260266636690151070805448399614437053910901 : Int) * 93750000000 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)))) = N3.frac (260266636690151070805448399614437053910901) (233384755846671072546758485606400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (116692377923335536273379242803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (4854833131129352327682993617661 : Int) * (116692377923335536273379242803200000000000000 : Int) = (130133319074192350794656013516262415112997 : Int) * 93750000000 * 3734156093546737160748135769702400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)))) = N3.frac (130133319074192350794656013516262415112997) (116692377923335536273379242803200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (233384755846671072546758485606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-7802126749175231253554646112045297672597531 : Int) * 233384755846671072546758485606400000000000000 + (260266636690151070805448399614437053910901 : Int) * 746831218709347432149627153940480000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-34846367558833739134886056166395495500413239 : Int) * 746831218709347432149627153940480000000000000 * 233384755846671072546758485606400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) = N3.frac (-34846367558833739134886056166395495500413239) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (116692377923335536273379242803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-39010633719615677495522613135541540179570871 : Int) * 116692377923335536273379242803200000000000000 + (130133319074192350794656013516262415112997 : Int) * 3734156093546737160748135769702400000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-34846367509241522270093620703021142895954967 : Int) * 3734156093546737160748135769702400000000000000 * 116692377923335536273379242803200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) = N3.frac (-34846367509241522270093620703021142895954967) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((46261879876887406795846060006487649 : Int) * 29873248748373897285985086157619200 - (46160561200312171581096862191132183 : Int) * 29873248748373897285985086157619200) * (14936624374186948642992543078809600 : Int) = (50659338287617607374598907677733 : Int) * 29873248748373897285985086157619200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))) = N3.frac (50659338287617607374598907677733) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((46261879877037773868376742783060667 : Int) * 5974649749674779457197017231523840 - (9232112240048392561534373486911833 : Int) * 29873248748373897285985086157619200) * (14936624374186948642992543078809600 : Int) = (50659338397905530352437674250751 : Int) * 29873248748373897285985086157619200 * 5974649749674779457197017231523840 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))) = N3.frac (50659338397905530352437674250751) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (50659338287617607374598907677733 : Int) * (466769511693342145093516971212800000000000000 : Int) = (1583104321471163784360343329137623280774089 : Int) * 93750000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)))) = N3.frac (1583104321471163784360343329137623280774089) (466769511693342145093516971212800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (50659338397905530352437674250751 : Int) * (466769511693342145093516971212800000000000000 : Int) = (1583104324917661377381042143551822858583083 : Int) * 93750000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)))) = N3.frac (1583104324917661377381042143551822858583083) (466769511693342145093516971212800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-34846367558833739134886056166395495500413239 : Int) * 466769511693342145093516971212800000000000000 + (1583104321471163784360343329137623280774089 : Int) * 3734156093546737160748135769702400000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-22181532987064428860003309533294509254220527 : Int) * 3734156093546737160748135769702400000000000000 * 466769511693342145093516971212800000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) = N3.frac (-22181532987064428860003309533294509254220527) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-34846367509241522270093620703021142895954967 : Int) * 466769511693342145093516971212800000000000000 + (1583104324917661377381042143551822858583083 : Int) * 3734156093546737160748135769702400000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-22181532909900231251045283554606560027290303 : Int) * 3734156093546737160748135769702400000000000000 * 466769511693342145093516971212800000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) = N3.frac (-22181532909900231251045283554606560027290303) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (5974649749674779457197017231523840 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((9232112240048392561534373486911833 : Int) * 29873248748373897285985086157619200 - (46019589181455250172489706283873239 : Int) * 5974649749674779457197017231523840) * (14936624374186948642992543078809600 : Int) = (70486009393356317591080575342963 : Int) * 5974649749674779457197017231523840 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) = N3.frac (70486009393356317591080575342963) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((46160561200312171581096862191132183 : Int) * 29873248748373897285985086157619200 - (46019589181388010224957514787300221 : Int) * 29873248748373897285985086157619200) * (14936624374186948642992543078809600 : Int) = (70486009462080678069673701915981 : Int) * 29873248748373897285985086157619200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) = N3.frac (70486009462080678069673701915981) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (70486009393356317591080575342963 : Int) * (466769511693342145093516971212800000000000000 : Int) = (2202687793518889588256815873603900224885679 : Int) * 93750000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo)))) = N3.frac (2202687793518889588256815873603900224885679) (466769511693342145093516971212800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (70486009462080678069673701915981 : Int) * (466769511693342145093516971212800000000000000 : Int) = (2202687795666525853189942958851181682694673 : Int) * 93750000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi)))) = N3.frac (2202687795666525853189942958851181682694673) (466769511693342145093516971212800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-22181532987064428860003309533294509254220527 : Int) * 466769511693342145093516971212800000000000000 + (2202687793518889588256815873603900224885679 : Int) * 3734156093546737160748135769702400000000000000) * (746831218709347432149627153940480000000000000 : Int) = (-912006127782662430789756508892661491027019 : Int) * 3734156093546737160748135769702400000000000000 * 466769511693342145093516971212800000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))))) = N3.frac (-912006127782662430789756508892661491027019) (746831218709347432149627153940480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (466769511693342145093516971212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-22181532909900231251045283554606560027290303 : Int) * 466769511693342145093516971212800000000000000 + (2202687795666525853189942958851181682694673 : Int) * 3734156093546737160748135769702400000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-4560030544568024425525739883797106565732919 : Int) * 3734156093546737160748135769702400000000000000 * 466769511693342145093516971212800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))))) = N3.frac (-4560030544568024425525739883797106565732919) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-5026486960412128832209309046839959 : Int) * 2987324874837389728598508615761920 - (-3078145177899254364656649540953037 : Int) * 2987324874837389728598508615761920) * (1493662437418694864299254307880960 : Int) = (-974170891256437233776329752943461 : Int) * 2987324874837389728598508615761920 * 2987324874837389728598508615761920 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))) = N3.frac (-974170891256437233776329752943461) (1493662437418694864299254307880960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-12566217401012769887167023927956643 : Int) * 7468312187093474321496271539404800 - (-7695362945403985671950573441525847 : Int) * 7468312187093474321496271539404800) * (1867078046773368580374067884851200 : Int) = (-1217713613902196053804112621607699 : Int) * 7468312187093474321496271539404800 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))) = N3.frac (-1217713613902196053804112621607699) (1867078046773368580374067884851200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (93353902338668429018703394242560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-974170891256437233776329752943461 : Int) * (93353902338668429018703394242560000000000000 : Int) = (-47380145908943150409375026175156565903939217 : Int) * 187500000000 * 1493662437418694864299254307880960 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)))) = N3.frac (-47380145908943150409375026175156565903939217) (93353902338668429018703394242560000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (1867078046773368580374067884851200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (116692377923335536273379242803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-1217713613902196053804112621607699 : Int) * (116692377923335536273379242803200000000000000 : Int) = (-59225182377990979639529626546992620720183303 : Int) * 187500000000 * 1867078046773368580374067884851200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)))) = N3.frac (-59225182377990979639529626546992620720183303) (116692377923335536273379242803200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (93353902338668429018703394242560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (93353902338668429018703394242560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 93353902338668429018703394242560000000000000 + (-47380145908943150409375026175156565903939217 : Int) * 1) * (93353902338668429018703394242560000000000000 : Int) = (-47380145908943150409375026175156565903939217 : Int) * 1 * 93353902338668429018703394242560000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) = N3.frac (-47380145908943150409375026175156565903939217) (93353902338668429018703394242560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (116692377923335536273379242803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (116692377923335536273379242803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 116692377923335536273379242803200000000000000 + (-59225182377990979639529626546992620720183303 : Int) * 1) * (116692377923335536273379242803200000000000000 : Int) = (-59225182377990979639529626546992620720183303 : Int) * 1 * 116692377923335536273379242803200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) = N3.frac (-59225182377990979639529626546992620720183303) (116692377923335536273379242803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (233384755846671072546758485606400 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-13952698133458836824562205827734019 : Int) * 7468312187093474321496271539404800 - (-12566217401012769887167023927956643 : Int) * 7468312187093474321496271539404800) * (233384755846671072546758485606400 : Int) = (-43327522888939591793599434368043 : Int) * 7468312187093474321496271539404800 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))) = N3.frac (-43327522888939591793599434368043) (233384755846671072546758485606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-27905396266091377161979845487181529 : Int) * 2987324874837389728598508615761920 - (-5026486960412128832209309046839959 : Int) * 14936624374186948642992543078809600) * (7468312187093474321496271539404800 : Int) = (-1386480732015366500466650126490867 : Int) * 14936624374186948642992543078809600 * 2987324874837389728598508615761920 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))) = N3.frac (-1386480732015366500466650126490867) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (233384755846671072546758485606400 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (23338475584667107254675848560640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-43327522888939591793599434368043 : Int) * (23338475584667107254675848560640000000000000 : Int) = (-941765125051573157061742066542616120704661 : Int) * 300000000000 * 233384755846671072546758485606400 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)))) = N3.frac (-941765125051573157061742066542616120704661) (23338475584667107254675848560640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-1386480732015366500466650126490867 : Int) * (746831218709347432149627153940480000000000000 : Int) = (-30136483992288655339870898718291118513960909 : Int) * 300000000000 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)))) = N3.frac (-30136483992288655339870898718291118513960909) (746831218709347432149627153940480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (93353902338668429018703394242560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (23338475584667107254675848560640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (93353902338668429018703394242560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-47380145908943150409375026175156565903939217 : Int) * 23338475584667107254675848560640000000000000 + (-941765125051573157061742066542616120704661 : Int) * 93353902338668429018703394242560000000000000) * (93353902338668429018703394242560000000000000 : Int) = (-51147206409149443037621994441327030386757861 : Int) * 93353902338668429018703394242560000000000000 * 23338475584667107254675848560640000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))))) = N3.frac (-51147206409149443037621994441327030386757861) (93353902338668429018703394242560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (116692377923335536273379242803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-59225182377990979639529626546992620720183303 : Int) * 746831218709347432149627153940480000000000000 + (-30136483992288655339870898718291118513960909 : Int) * 116692377923335536273379242803200000000000000) * (3734156093546737160748135769702400000000000000 : Int) = (-2045888256057154625164302543095219455615670241 : Int) * 116692377923335536273379242803200000000000000 * 746831218709347432149627153940480000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))))) = N3.frac (-2045888256057154625164302543095219455615670241) (3734156093546737160748135769702400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-7365198144271097053604635176269289 : Int) * 14936624374186948642992543078809600 - (-27905396266091377161979845487181529 : Int) * 3734156093546737160748135769702400) * (14936624374186948642992543078809600 : Int) = (-1555396310993011052438695217895627 : Int) * 3734156093546737160748135769702400 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo))) = N3.frac (-1555396310993011052438695217895627) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-29460792576458487475038194586790647 : Int) * 7468312187093474321496271539404800 - (-13952698133458836824562205827734019 : Int) * 14936624374186948642992543078809600) * (14936624374186948642992543078809600 : Int) = (-1555396309540813825913782931322609 : Int) * 14936624374186948642992543078809600 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi))) = N3.frac (-1555396309540813825913782931322609) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-1555396310993011052438695217895627 : Int) * (7468312187093474321496271539404800000000000000 : Int) = (-3467256153875205566736695614829621345130303 : Int) * 500000000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)))) = N3.frac (-3467256153875205566736695614829621345130303) (7468312187093474321496271539404800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1555396309540813825913782931322609 : Int) * (7468312187093474321496271539404800000000000000 : Int) = (-3467256150637998602362178270498017434418701 : Int) * 500000000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)))) = N3.frac (-3467256150637998602362178270498017434418701) (7468312187093474321496271539404800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (93353902338668429018703394242560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-51147206409149443037621994441327030386757861 : Int) * 7468312187093474321496271539404800000000000000 + (-3467256153875205566736695614829621345130303 : Int) * 93353902338668429018703394242560000000000000) * (7468312187093474321496271539404800000000000000 : Int) = (-4095243768885830648576496250920992052285759183 : Int) * 93353902338668429018703394242560000000000000 * 7468312187093474321496271539404800000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo))))) = N3.frac (-4095243768885830648576496250920992052285759183) (7468312187093474321496271539404800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-2045888256057154625164302543095219455615670241 : Int) * 7468312187093474321496271539404800000000000000 + (-3467256150637998602362178270498017434418701 : Int) * 3734156093546737160748135769702400000000000000) * (7468312187093474321496271539404800000000000000 : Int) = (-4095243768264947248930967264460936928665759183 : Int) * 3734156093546737160748135769702400000000000000 * 7468312187093474321496271539404800000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi))))) = N3.frac (-4095243768264947248930967264460936928665759183) (7468312187093474321496271539404800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1493662437418694864299254307880960 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-3053063649691297335334141213220169 : Int) * 14936624374186948642992543078809600 - (-29460792576458487475038194586790647 : Int) * 1493662437418694864299254307880960) * (14936624374186948642992543078809600 : Int) = (-1069843920454485878303217545411043 : Int) * 1493662437418694864299254307880960 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo))) = N3.frac (-1069843920454485878303217545411043) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (3734156093546737160748135769702400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (597464974967477945719701723152384 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-30530636496879353379575316383915181 : Int) * 3734156093546737160748135769702400 - (-7365198144271097053604635176269289 : Int) * 14936624374186948642992543078809600) * (597464974967477945719701723152384 : Int) = (-42793756791798606606271027153521 : Int) * 14936624374186948642992543078809600 * 3734156093546737160748135769702400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi))) = N3.frac (-42793756791798606606271027153521) (597464974967477945719701723152384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1069843920454485878303217545411043 : Int) * (1 : Int) = (0 : Int) * 1 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (597464974967477945719701723152384 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-42793756791798606606271027153521 : Int) * (1 : Int) = (0 : Int) * 1 * 597464974967477945719701723152384 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-4095243768885830648576496250920992052285759183 : Int) * 1 + (0 : Int) * 7468312187093474321496271539404800000000000000) * (7468312187093474321496271539404800000000000000 : Int) = (-4095243768885830648576496250920992052285759183 : Int) * 7468312187093474321496271539404800000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo))))) = N3.frac (-4095243768885830648576496250920992052285759183) (7468312187093474321496271539404800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-4095243768264947248930967264460936928665759183 : Int) * 1 + (0 : Int) * 7468312187093474321496271539404800000000000000) * (7468312187093474321496271539404800000000000000 : Int) = (-4095243768264947248930967264460936928665759183 : Int) * 7468312187093474321496271539404800000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi))))) = N3.frac (-4095243768264947248930967264460936928665759183) (7468312187093474321496271539404800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((42486346864465138027439854941544269 : Int) * 29873248748373897285985086157619200 - (46019589181455250172489706283873239 : Int) * 29873248748373897285985086157619200) * (2987324874837389728598508615761920 : Int) = (-353324231699011214504985134232897 : Int) * 29873248748373897285985086157619200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) = N3.frac (-353324231699011214504985134232897) (2987324874837389728598508615761920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (29873248748373897285985086157619200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((42486346864861917649073208298117287 : Int) * 29873248748373897285985086157619200 - (46019589181388010224957514787300221 : Int) * 29873248748373897285985086157619200) * (14936624374186948642992543078809600 : Int) = (-1766621158263046287942153244591467 : Int) * 29873248748373897285985086157619200 * 29873248748373897285985086157619200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) = N3.frac (-1766621158263046287942153244591467) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (746831218709347432149627153940480 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((7338644695801501093763290514617929 : Int) * 746831218709347432149627153940480 - (1122082784336949849594434158558671 : Int) * 7468312187093474321496271539404800) * (7468312187093474321496271539404800 : Int) = (-3882183147567997402181051070968781 : Int) * 7468312187093474321496271539404800 * 746831218709347432149627153940480 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo))) = N3.frac (-3882183147567997402181051070968781) (7468312187093474321496271539404800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (233384755846671072546758485606400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((14677289391636622161292676777522367 : Int) * 14936624374186948642992543078809600 - (22441655686705377018122587422886911 : Int) * 14936624374186948642992543078809600) * (233384755846671072546758485606400 : Int) = (-121318223360449294637967353833821 : Int) * 14936624374186948642992543078809600 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi))) = N3.frac (-121318223360449294637967353833821) (233384755846671072546758485606400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-353324231699011214504985134232897 : Int) * 7468312187093474321496271539404800 + (-3882183147567997402181051070968781 : Int) * 2987324874837389728598508615761920) * (14936624374186948642992543078809600 : Int) = (-9530987453631050876887027813102047 : Int) * 2987324874837389728598508615761920 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)))) = N3.frac (-9530987453631050876887027813102047) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (233384755846671072546758485606400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-1766621158263046287942153244591467 : Int) * 233384755846671072546758485606400 + (-121318223360449294637967353833821 : Int) * 14936624374186948642992543078809600) * (14936624374186948642992543078809600 : Int) = (-9530987453331801144772063889956011 : Int) * 14936624374186948642992543078809600 * 233384755846671072546758485606400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)))) = N3.frac (-9530987453331801144772063889956011) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (44514609498342718610145280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-29688258928032600000 : Int) * (157148464642155793327314923 : Int) * (44514609498342718610145280000000000000000 : Int) = (-23327321542195485481819571839424265052449 : Int) * 135847807306954097321 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-23327321542195485481819571839424265052449) (44514609498342718610145280000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (356116875986741748881162240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-29688258928032600000 : Int) * (1257187716482548928405104471 : Int) * (356116875986741748881162240000000000000000 : Int) = (-186618572240379751497385033535022367468773 : Int) * 135847807306954097321 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-186618572240379751497385033535022367468773) (356116875986741748881162240000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-7695362945403985671950573441525847 : Int) * 14936624374186948642992543078809600 - (14677289391636622161292676777522367 : Int) * 7468312187093474321496271539404800) * (14936624374186948642992543078809600 : Int) = (-30068015282444593505193823660574061 : Int) * 7468312187093474321496271539404800 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo))) = N3.frac (-30068015282444593505193823660574061) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (2987324874837389728598508615761920 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (7468312187093474321496271539404800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-3078145177899254364656649540953037 : Int) * 7468312187093474321496271539404800 - (7338644695801501093763290514617929 : Int) * 2987324874837389728598508615761920) * (14936624374186948642992543078809600 : Int) = (-30068015281099274010809828734001043 : Int) * 2987324874837389728598508615761920 * 7468312187093474321496271539404800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi))) = N3.frac (-30068015281099274010809828734001043) (14936624374186948642992543078809600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (44514609498342718610145280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-23327321542195485481819571839424265052449 : Int) * 14936624374186948642992543078809600 + (-30068015282444593505193823660574061 : Int) * 44514609498342718610145280000000000000000) * (91165920252605887713577533440000000000000000 : Int) = (-231294955607555718922490504492949372610618677 : Int) * 44514609498342718610145280000000000000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) = N3.frac (-231294955607555718922490504492949372610618677) (91165920252605887713577533440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (356116875986741748881162240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-186618572240379751497385033535022367468773 : Int) * 14936624374186948642992543078809600 + (-30068015281099274010809828734001043 : Int) * 356116875986741748881162240000000000000000) * (91165920252605887713577533440000000000000000 : Int) = (-231294955574465402484464777166515060788802763 : Int) * 356116875986741748881162240000000000000000 * 14936624374186948642992543078809600 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) = N3.frac (-231294955574465402484464777166515060788802763) (91165920252605887713577533440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-231294955607555718922490504492949372610618677 : Int) * 1 + (0 : Int) * 91165920252605887713577533440000000000000000) * (91165920252605887713577533440000000000000000 : Int) = (-231294955607555718922490504492949372610618677 : Int) * 91165920252605887713577533440000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) + (0 : Rat)) = N3.frac (-231294955607555718922490504492949372610618677) (91165920252605887713577533440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-231294955574465402484464777166515060788802763 : Int) * 1 + (0 : Int) * 91165920252605887713577533440000000000000000) * (91165920252605887713577533440000000000000000 : Int) = (-231294955574465402484464777166515060788802763 : Int) * 91165920252605887713577533440000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) + (0 : Rat)) = N3.frac (-231294955574465402484464777166515060788802763) (91165920252605887713577533440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (22791480063151471928394383360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-9530987453631050876887027813102047 : Int) * 91165920252605887713577533440000000000000000 - (-231294955574465402484464777166515060788802763 : Int) * 14936624374186948642992543078809600) * (22791480063151471928394383360000000000000000 : Int) = (43280606182387330118053712887359284301204597 : Int) * 14936624374186948642992543078809600 * 91165920252605887713577533440000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) + (0 : Rat))) = N3.frac (43280606182387330118053712887359284301204597) (22791480063151471928394383360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (14936624374186948642992543078809600 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (91165920252605887713577533440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (45582960126302943856788766720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-9530987453331801144772063889956011 : Int) * 91165920252605887713577533440000000000000000 - (-231294955607555718922490504492949372610618677 : Int) * 14936624374186948642992543078809600) * (45582960126302943856788766720000000000000000 : Int) = (86561212382233056162990662738552289454723401 : Int) * 14936624374186948642992543078809600 * 91165920252605887713577533440000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) + (0 : Rat))) = N3.frac (86561212382233056162990662738552289454723401) (45582960126302943856788766720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (746831218709347432149627153940480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (373415609354673716074813576970240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-912006127782662430789756508892661491027019 : Int) * (373415609354673716074813576970240000000000000 : Int) = (-912006127782662430789756508892661491027019 : Int) * 1 * 746831218709347432149627153940480000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo)))))) = N3.frac (-912006127782662430789756508892661491027019) (373415609354673716074813576970240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (3734156093546737160748135769702400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (1867078046773368580374067884851200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-4560030544568024425525739883797106565732919 : Int) * (1867078046773368580374067884851200000000000000 : Int) = (-4560030544568024425525739883797106565732919 : Int) * 1 * 3734156093546737160748135769702400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi)))))) = N3.frac (-4560030544568024425525739883797106565732919) (1867078046773368580374067884851200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (22791480063151471928394383360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (1867078046773368580374067884851200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (46676951169334214509351697121280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((43280606182387330118053712887359284301204597 : Int) * 1867078046773368580374067884851200000000000000 - (-4560030544568024425525739883797106565732919 : Int) * 22791480063151471928394383360000000000000000) * (46676951169334214509351697121280000000000000000 : Int) = (88752682225143452692412147490406741913010337631 : Int) * 22791480063151471928394383360000000000000000 * 1867078046773368580374067884851200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))))))) = N3.frac (88752682225143452692412147490406741913010337631) (46676951169334214509351697121280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (45582960126302943856788766720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (373415609354673716074813576970240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (46676951169334214509351697121280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((86561212382233056162990662738552289454723401 : Int) * 373415609354673716074813576970240000000000000 - (-912006127782662430789756508892661491027019 : Int) * 45582960126302943856788766720000000000000000) * (46676951169334214509351697121280000000000000000 : Int) = (88752682245379482314751158207889127088015139999 : Int) * 45582960126302943856788766720000000000000000 * 373415609354673716074813576970240000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))))))) = N3.frac (88752682245379482314751158207889127088015139999) (46676951169334214509351697121280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (46676951169334214509351697121280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((88752682225143452692412147490406741913010337631 : Int) * 7468312187093474321496271539404800000000000000 - (-4095243768264947248930967264460936928665759183 : Int) * 46676951169334214509351697121280000000000000000) * (186707804677336858037406788485120000000000000000 : Int) = (457391823107197491992922771573150390868685330099 : Int) * 46676951169334214509351697121280000000000000000 * 7468312187093474321496271539404800000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)))))) = N3.frac (457391823107197491992922771573150390868685330099) (186707804677336858037406788485120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (46676951169334214509351697121280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (7468312187093474321496271539404800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((88752682245379482314751158207889127088015139999 : Int) * 7468312187093474321496271539404800000000000000 - (-4095243768885830648576496250920992052285759183 : Int) * 46676951169334214509351697121280000000000000000) * (186707804677336858037406788485120000000000000000 : Int) = (457391823203663695473417039104581309659204539571 : Int) * 46676951169334214509351697121280000000000000000 * 7468312187093474321496271539404800000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)))))) = N3.frac (457391823203663695473417039104581309659204539571) (186707804677336858037406788485120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (26076392283 : Int) * (549755813888 : Int) = (26076392283 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G036082FS48.d.lo) = N3.frac (26076392283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (3259549149 : Int) * (68719476736 : Int) = (3259549149 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G036082FS48.d.hi) = N3.frac (3259549149) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((457391823107197491992922771573150390868685330099 : Int) * 68719476736 - (3259549149 : Int) * 186707804677336858037406788485120000000000000000) * (186707804677336858037406788485120000000000000000 : Int) = (448535771013179527798828196976570390868685330099 : Int) * 186707804677336858037406788485120000000000000000 * 68719476736 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G036082FS48.d.hi)) = N3.frac (448535771013179527798828196976570390868685330099) (186707804677336858037406788485120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((457391823203663695473417039104581309659204539571 : Int) * 549755813888 - (26076392283 : Int) * 186707804677336858037406788485120000000000000000) * (186707804677336858037406788485120000000000000000 : Int) = (448535771418359873384375650669973809659204539571 : Int) * 186707804677336858037406788485120000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G036082FS48.d.lo)) = N3.frac (448535771418359873384375650669973809659204539571) (186707804677336858037406788485120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G036082D.lo = N3.frac (448535771013179527798828196976570390868685330099) (186707804677336858037406788485120000000000000000) := by simp only [q11EdgeS005G036082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G036082D.hi = N3.frac (448535771418359873384375650669973809659204539571) (186707804677336858037406788485120000000000000000) := by simp only [q11EdgeS005G036082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (448535771013179527798828196976570390868685330099 : Int) * 186707804677336858037406788485120000000000000000 = (448535771013179527798828196976570390868685330099 : Int) * 186707804677336858037406788485120000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.lo)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G036082FS48.d.hi)) = q11EdgeS005G036082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (186707804677336858037406788485120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (448535771418359873384375650669973809659204539571 : Int) * 186707804677336858037406788485120000000000000000 = (448535771418359873384375650669973809659204539571 : Int) * 186707804677336858037406788485120000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E2.l.hi) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E2.a.hi)))) - (((q11EdgeS005G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * q11EdgeS005G036082E0.l.lo) + (q11EdgeS005G036082Yp * q11EdgeS005G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 0 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 5 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 6 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 7 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082PE.getD 8 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 0 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 1 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 2 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 4 dflt).l.hi) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G036082Xp * (q11EdgeS005G036082FE.getD 3 dflt).l.lo) + (q11EdgeS005G036082Yp * (q11EdgeS005G036082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G036082FS48.d.lo)) = q11EdgeS005G036082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G036082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G036082C q11LiteralS005G036082S = q11EdgeS005G036082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G036082C q11LiteralS005G036082S q11EdgeS005G036082X q11EdgeS005G036082Y q11EdgeS005G036082PE q11EdgeS005G036082FE q11EdgeS005G036082E0 q11EdgeS005G036082E2 q11LiteralS005G036082FS48 q11EdgeS005G036082W
    q11EdgeS005G036082X_exact q11EdgeS005G036082Y_exact q11EdgeS005G036082PE_exact q11EdgeS005G036082FE_exact q11EdgeS005G036082E0_exact q11EdgeS005G036082E2_exact q11LiteralS005G036082FS48_exact q11EdgeS005G036082WCore_exact
theorem q11EdgeS005G036082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G036082C q11LiteralS005G036082S = (q11EdgeS005G036082W, q11EdgeS005G036082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G036082C q11LiteralS005G036082S q11EdgeS005G036082X q11EdgeS005G036082Y q11EdgeS005G036082Xp q11EdgeS005G036082Yp q11EdgeS005G036082PE q11EdgeS005G036082FE q11EdgeS005G036082E0 q11EdgeS005G036082E2 q11LiteralS005G036082FS48 q11EdgeS005G036082W q11EdgeS005G036082D
    q11EdgeS005G036082X_exact q11EdgeS005G036082Y_exact q11EdgeS005G036082Xp_exact q11EdgeS005G036082Yp_exact q11EdgeS005G036082PE_exact q11EdgeS005G036082FE_exact q11EdgeS005G036082E0_exact q11EdgeS005G036082E2_exact q11LiteralS005G036082FS48_exact q11EdgeS005G036082WCore_exact q11EdgeS005G036082DCore_exact
def q11EdgeS005G036082TAtanMagnitude : Rat := ((11612398861 : Rat) / 1000000000)
def q11EdgeS005G036082TAtanReduced : Rat := ((1000000000 : Rat) / 11612398861)
def q11EdgeS005G036082TAtanRatio : Rat := ((1000000000 : Rat) / 11612398861)
def q11EdgeS005G036082TAtanDown : Rat := ((94684280219 : Rat) / 1099511627776)
def q11EdgeS005G036082TAtanUp : Rat := ((23671070055 : Rat) / 274877906944)
def q11EdgeS005G036082TAtanIndex : Nat := 0
theorem q11EdgeS005G036082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G036082T = q11EdgeS005G036082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G036082T = N3.frac (11612398861) (1000000000) := by simp only [q11LiteralS005G036082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (11612398861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G036082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G036082TAtanMagnitude = N3.frac (11612398861) (1000000000) := by simp only [q11EdgeS005G036082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11612398861 : Int) * 1000000000 = (11612398861 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G036082T = q11EdgeS005G036082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G036082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082TAtanMagnitude = q11EdgeS005G036082TAtanReduced := by
  have hBridge1 : q11EdgeS005G036082TAtanMagnitude = N3.frac (11612398861) (1000000000) := by simp only [q11EdgeS005G036082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G036082TAtanReduced = N3.frac (1000000000) (11612398861) := by simp only [q11EdgeS005G036082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (11612398861 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G036082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (11612398861 : Int) = (1000000000 : Int) * 1 * (11612398861 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G036082TAtanMagnitude) = N3.frac (1000000000) (11612398861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G036082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G036082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G036082TAtanMagnitude) = N3.frac (1000000000) (11612398861) := hBridge14.trans hBridge13
  have hInt16 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 11612398861 = (1000000000 : Int) * 11612398861 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G036082TAtanMagnitude) = q11EdgeS005G036082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G036082TAtanIndex_exact : atIdx q11EdgeS005G036082TAtanReduced = q11EdgeS005G036082TAtanIndex := by
  have hBridge1 : q11EdgeS005G036082TAtanReduced = N3.frac (1000000000) (11612398861) := by simp only [q11EdgeS005G036082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt26 : 0 < (11612398861 : Int) := by decide +kernel
  have hInt27 : 0 < (8 : Int) := by decide +kernel
  have hInt28 : (1000000000 : Int) * 8 < (1 : Int) * 11612398861 := by decide +kernel
  have hBridge29 : q11EdgeS005G036082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS005G036082TAtanIndex]
theorem q11EdgeS005G036082TAtanRatio_exact : (q11EdgeS005G036082TAtanReduced - (q11EdgeS005G036082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082TAtanReduced * ((q11EdgeS005G036082TAtanIndex : Rat) / 4)) = q11EdgeS005G036082TAtanRatio := by
  have hBridge1 : q11EdgeS005G036082TAtanReduced = N3.frac (1000000000) (11612398861) := by simp only [q11EdgeS005G036082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G036082TAtanRatio = N3.frac (1000000000) (11612398861) := by simp only [q11EdgeS005G036082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS005G036082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G036082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 1 - (0 : Int) * 11612398861) * (11612398861 : Int) = (1000000000 : Int) * 11612398861 * 1 := by decide +kernel
  have hBridge18 : (q11EdgeS005G036082TAtanReduced - ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (1000000000) (11612398861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11612398861 * 1 := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082TAtanReduced * ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G036082TAtanReduced * ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1000000000 : Int) * 1 * (11612398861 : Int) = (1000000000 : Int) * 11612398861 * (1 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G036082TAtanReduced - ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082TAtanReduced * ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (1000000000) (11612398861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11612398861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1000000000 : Int) * 11612398861 = (1000000000 : Int) * 11612398861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082TAtanReduced - ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082TAtanReduced * ((q11EdgeS005G036082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082TAtanDown_exact : rdn q11EdgeS005G036082TAtanRatio = q11EdgeS005G036082TAtanDown := by
  have hBridge1 : q11EdgeS005G036082TAtanRatio = N3.frac (1000000000) (11612398861) := by simp only [q11EdgeS005G036082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (11612398861 : Nat) := by decide +kernel
  have hInt3 : (94684280219 : Int) * 11612398861 ≤ (1000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1000000000 : Int) * 1099511627776 < ((94684280219 : Int)+1) * 11612398861 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G036082TAtanRatio * (1099511627776 : Rat)⌋ = (94684280219 : Int) := N3.floor_mul (94684280219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G036082TAtanRatio) = N3.frac (94684280219) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (94684280219 : Int) * 1099511627776 = (94684280219 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G036082TAtanRatio) = q11EdgeS005G036082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G036082TAtanUp_exact : rup q11EdgeS005G036082TAtanRatio = q11EdgeS005G036082TAtanUp := by
  have hBridge1 : q11EdgeS005G036082TAtanRatio = N3.frac (1000000000) (11612398861) := by simp only [q11EdgeS005G036082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G036082TAtanRatio) = N3.frac (-1000000000) (11612398861) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (1000000000) (11612398861))
  have hInt3 : 0 < (11612398861 : Nat) := by decide +kernel
  have hInt4 : (-94684280220 : Int) * 11612398861 ≤ (-1000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-1000000000 : Int) * 1099511627776 < ((-94684280220 : Int)+1) * 11612398861 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G036082TAtanRatio) * (1099511627776 : Rat)⌋ = (-94684280220 : Int) := N3.floor_mul (-94684280220 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G036082TAtanRatio) = N3.frac (94684280220) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082TAtanUp = N3.frac (23671070055) (274877906944) := by simp only [q11EdgeS005G036082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (94684280220 : Int) * 274877906944 = (23671070055 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G036082TAtanRatio) = q11EdgeS005G036082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G036082TAtanH0 : Rat := ((8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082TAtanH1 : Rat := ((2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082TAtanH2 : Rat := ((1217976446585671884228925948825474131847500437848198766811797207928579854893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082TAtanH3 : Rat := ((143859187561108579420090257592645400332050751888975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082TAtanH4 : Rat := ((13217497999475609889576287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082TAtanP1 : Rat := ((8965112920590114687961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082TAtanP2 : Rat := ((80373249678931816026990094457187308398337521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082TAtanP3 : Rat := ((720555259166406910817326356580712643726601220207085740896073284681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082TAtanP4 : Rat := ((6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082TAtanP5 : Rat := ((57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082TAtanP6 : Rat := ((519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082TAtanH6_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 6 0 = q11EdgeS005G036082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G036082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G036082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G036082TAtanH5_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 5 1 = q11EdgeS005G036082TAtanH5 := by
  have hBridge1 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (-8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-8965112920590114687961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH6)) = q11EdgeS005G036082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 5 0 q11EdgeS005G036082TAtanH6 q11EdgeS005G036082TAtanH5
    q11EdgeS005G036082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_303fe89002ac4eb2 : q11EdgeS005G036082TAtanH4 = N3.frac (13217497999475609889576287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanH4_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 4 2 = q11EdgeS005G036082TAtanH4 := by
  have hBridge1 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (-8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-8965112920590114687961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8965112920590114687961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH5) = N3.frac (-8965112920590114687961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8965112920590114687961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217497999475609889576287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH5)) = N3.frac (13217497999475609889576287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082TAtanH4 = N3.frac (13217497999475609889576287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_303fe89002ac4eb2
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13217497999475609889576287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217497999475609889576287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH5)) = q11EdgeS005G036082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 4 1 q11EdgeS005G036082TAtanH5 q11EdgeS005G036082TAtanH4
    q11EdgeS005G036082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4fa33891252ee434 : q11EdgeS005G036082TAtanH3 = N3.frac (143859187561108579420090257592645400332050751888975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanH3_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 3 3 = q11EdgeS005G036082TAtanH3 := by
  have hBridge1 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (-8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082TAtanH4 = N3.frac (13217497999475609889576287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_303fe89002ac4eb2
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-8965112920590114687961 : Int) * (13217497999475609889576287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-118496362092972783153505835180945516269509980807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH4) = N3.frac (-118496362092972783153505835180945516269509980807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-118496362092972783153505835180945516269509980807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143859187561108579420090257592645400332050751888975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH4)) = N3.frac (143859187561108579420090257592645400332050751888975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082TAtanH3 = N3.frac (143859187561108579420090257592645400332050751888975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4fa33891252ee434
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143859187561108579420090257592645400332050751888975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143859187561108579420090257592645400332050751888975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH4)) = q11EdgeS005G036082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 3 2 q11EdgeS005G036082TAtanH4 q11EdgeS005G036082TAtanH3
    q11EdgeS005G036082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b0d86d906235e098 : q11EdgeS005G036082TAtanH2 = N3.frac (1217976446585671884228925948825474131847500437848198766811797207928579854893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanH2_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 2 4 = q11EdgeS005G036082TAtanH2 := by
  have hBridge1 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (-8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082TAtanH3 = N3.frac (143859187561108579420090257592645400332050751888975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4fa33891252ee434
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-8965112920590114687961 : Int) * (143859187561108579420090257592645400332050751888975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1289713861149691234459843837873679924189180537321034233295177913441129975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH3) = N3.frac (-1289713861149691234459843837873679924189180537321034233295177913441129975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1289713861149691234459843837873679924189180537321034233295177913441129975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217976446585671884228925948825474131847500437848198766811797207928579854893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH3)) = N3.frac (1217976446585671884228925948825474131847500437848198766811797207928579854893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082TAtanH2 = N3.frac (1217976446585671884228925948825474131847500437848198766811797207928579854893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0d86d906235e098
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1217976446585671884228925948825474131847500437848198766811797207928579854893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217976446585671884228925948825474131847500437848198766811797207928579854893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH3)) = q11EdgeS005G036082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 2 3 q11EdgeS005G036082TAtanH3 q11EdgeS005G036082TAtanH2
    q11EdgeS005G036082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_fa2f434ee7a3d28c : q11EdgeS005G036082TAtanH1 = N3.frac (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanH1_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 1 5 = q11EdgeS005G036082TAtanH1 := by
  have hBridge1 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (-8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082TAtanH2 = N3.frac (1217976446585671884228925948825474131847500437848198766811797207928579854893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b0d86d906235e098
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-8965112920590114687961 : Int) * (1217976446585671884228925948825474131847500437848198766811797207928579854893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10919296378259642686902239609353800517933130166821608856391111046783486406523344453804053354043173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH2) = N3.frac (-10919296378259642686902239609353800517933130166821608856391111046783486406523344453804053354043173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10919296378259642686902239609353800517933130166821608856391111046783486406523344453804053354043173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH2)) = N3.frac (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082TAtanH1 = N3.frac (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa2f434ee7a3d28c
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH2)) = q11EdgeS005G036082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 1 4 q11EdgeS005G036082TAtanH2 q11EdgeS005G036082TAtanH1
    q11EdgeS005G036082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_01502ae47a26a864 : q11EdgeS005G036082TAtanH0 = N3.frac (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanH0_exact : hsum (-q11EdgeS005G036082TAtanDown ^ 2) 0 6 = q11EdgeS005G036082TAtanH0 := by
  have hBridge1 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (-8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082TAtanH1 = N3.frac (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa2f434ee7a3d28c
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-8965112920590114687961 : Int) * (2456145730110391502479347831016478891848190593155112340432441945987880296870116490822717157057702107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22019623819864911556246649476588957949362567764029299265724508298372078695641602511055131852171242400284189347743997233827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH1) = N3.frac (-22019623819864911556246649476588957949362567764029299265724508298372078695641602511055131852171242400284189347743997233827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22019623819864911556246649476588957949362567764029299265724508298372078695641602511055131852171242400284189347743997233827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH1)) = N3.frac (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082TAtanH0 = N3.frac (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01502ae47a26a864
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G036082TAtanDown ^ 2)) * q11EdgeS005G036082TAtanH1)) = q11EdgeS005G036082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G036082TAtanDown ^ 2) 0 5 q11EdgeS005G036082TAtanH1 q11EdgeS005G036082TAtanH0
    q11EdgeS005G036082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G036082TAtanP0_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G036082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_bb3aefc842229401 : q11EdgeS005G036082TAtanP1 = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanP1_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082TAtanP1 := by
  have hBridge1 : q11EdgeS005G036082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge9 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (8965112920590114687961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G036082TAtanP0 * (q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G036082TAtanP1 = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb3aefc842229401
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8965112920590114687961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8965112920590114687961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082TAtanP0 * (q11EdgeS005G036082TAtanDown ^ 2)) = q11EdgeS005G036082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082TAtanDown ^ 2) 0 q11EdgeS005G036082TAtanP0 q11EdgeS005G036082TAtanP1 q11EdgeS005G036082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a7a6a237ffb42cf : q11EdgeS005G036082TAtanP2 = N3.frac (80373249678931816026990094457187308398337521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanP2_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082TAtanP2 := by
  have hBridge1 : q11EdgeS005G036082TAtanP1 = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb3aefc842229401
  have hBridge2 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge9 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8965112920590114687961 : Int) * (8965112920590114687961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80373249678931816026990094457187308398337521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G036082TAtanP1 * (q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (80373249678931816026990094457187308398337521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G036082TAtanP2 = N3.frac (80373249678931816026990094457187308398337521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a7a6a237ffb42cf
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80373249678931816026990094457187308398337521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80373249678931816026990094457187308398337521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082TAtanP1 * (q11EdgeS005G036082TAtanDown ^ 2)) = q11EdgeS005G036082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082TAtanDown ^ 2) 1 q11EdgeS005G036082TAtanP1 q11EdgeS005G036082TAtanP2 q11EdgeS005G036082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e7ee8c289f2d167 : q11EdgeS005G036082TAtanP3 = N3.frac (720555259166406910817326356580712643726601220207085740896073284681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanP3_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082TAtanP3 := by
  have hBridge1 : q11EdgeS005G036082TAtanP2 = N3.frac (80373249678931816026990094457187308398337521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a7a6a237ffb42cf
  have hBridge2 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge9 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (80373249678931816026990094457187308398337521 : Int) * (8965112920590114687961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (720555259166406910817326356580712643726601220207085740896073284681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G036082TAtanP2 * (q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (720555259166406910817326356580712643726601220207085740896073284681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G036082TAtanP3 = N3.frac (720555259166406910817326356580712643726601220207085740896073284681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e7ee8c289f2d167
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (720555259166406910817326356580712643726601220207085740896073284681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (720555259166406910817326356580712643726601220207085740896073284681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082TAtanP2 * (q11EdgeS005G036082TAtanDown ^ 2)) = q11EdgeS005G036082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082TAtanDown ^ 2) 2 q11EdgeS005G036082TAtanP2 q11EdgeS005G036082TAtanP3 q11EdgeS005G036082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9594112a5eb619d : q11EdgeS005G036082TAtanP4 = N3.frac (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanP4_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082TAtanP4 := by
  have hBridge1 : q11EdgeS005G036082TAtanP3 = N3.frac (720555259166406910817326356580712643726601220207085740896073284681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e7ee8c289f2d167
  have hBridge2 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge9 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (720555259166406910817326356580712643726601220207085740896073284681 : Int) * (8965112920590114687961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G036082TAtanP3 * (q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G036082TAtanP4 = N3.frac (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9594112a5eb619d
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082TAtanP3 * (q11EdgeS005G036082TAtanDown ^ 2)) = q11EdgeS005G036082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082TAtanDown ^ 2) 3 q11EdgeS005G036082TAtanP3 q11EdgeS005G036082TAtanP4 q11EdgeS005G036082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9b663d54542da54 : q11EdgeS005G036082TAtanP5 = N3.frac (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanP5_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082TAtanP5 := by
  have hBridge1 : q11EdgeS005G036082TAtanP4 = N3.frac (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9594112a5eb619d
  have hBridge2 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge9 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6459859263951913268067341978388794443466637807630040094512745231550529961439716636425441 : Int) * (8965112920590114687961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G036082TAtanP4 * (q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G036082TAtanP5 = N3.frac (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9b663d54542da54
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082TAtanP4 * (q11EdgeS005G036082TAtanDown ^ 2)) = q11EdgeS005G036082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082TAtanDown ^ 2) 4 q11EdgeS005G036082TAtanP4 q11EdgeS005G036082TAtanP5 q11EdgeS005G036082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_c88a0f37bbfa8ecc : q11EdgeS005G036082TAtanP6 = N3.frac (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanP6_exact : (q11EdgeS005G036082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082TAtanP6 := by
  have hBridge1 : q11EdgeS005G036082TAtanP5 = N3.frac (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9b663d54542da54
  have hBridge2 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (94684280219 : Int) * (94684280219 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8965112920590114687961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G036082TAtanDown ^ 2) = (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanDown) := pow_two q11EdgeS005G036082TAtanDown
  have hBridge9 : (q11EdgeS005G036082TAtanDown ^ 2) = N3.frac (8965112920590114687961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (57913367752449045732088909434406237105458544036689832656397639635345355390804237098755843471014179602156815801 : Int) * (8965112920590114687961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G036082TAtanP5 * (q11EdgeS005G036082TAtanDown ^ 2)) = N3.frac (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G036082TAtanP6 = N3.frac (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c88a0f37bbfa8ecc
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082TAtanP5 * (q11EdgeS005G036082TAtanDown ^ 2)) = q11EdgeS005G036082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082TAtanDown ^ 2) 5 q11EdgeS005G036082TAtanP5 q11EdgeS005G036082TAtanP6 q11EdgeS005G036082TAtanP5_exact hBridge19
def q11EdgeS005G036082TAtanSeries : QI := ⟨((13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Rat) / (45045 * 2 ^ 520)), ((13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082TAtanShifted : QI := ⟨((13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Rat) / (45045 * 2 ^ 520)), ((13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082TAtanPositive : QI := ⟨((4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G036082TAtanValue : QI := ⟨((1632657562243 : Rat) / 1099511627776), ((1632657562245 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b2ec0da141456117 : q11EdgeS005G036082TAtanSeries.lo = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_557e7e170e8335e4 : q11EdgeS005G036082TAtanSeries.hi = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G036082TAtanSeries_exact : atser q11EdgeS005G036082TAtanRatio = q11EdgeS005G036082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G036082TAtanRatio q11EdgeS005G036082TAtanDown q11EdgeS005G036082TAtanUp q11EdgeS005G036082TAtanH0 q11EdgeS005G036082TAtanP6 q11EdgeS005G036082TAtanSeries
    q11EdgeS005G036082TAtanDown_exact q11EdgeS005G036082TAtanUp_exact q11EdgeS005G036082TAtanH0_exact q11EdgeS005G036082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G036082TAtanSeries.lo = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2ec0da141456117
      have hBridge3 : q11EdgeS005G036082TAtanSeries.hi = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_557e7e170e8335e4
      have hBridge4 : q11EdgeS005G036082TAtanDown = N3.frac (94684280219) (1099511627776) := by simp only [q11EdgeS005G036082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G036082TAtanUp = N3.frac (23671070055) (274877906944) := by simp only [q11EdgeS005G036082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G036082TAtanH0 = N3.frac (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01502ae47a26a864
      have hBridge7 : q11EdgeS005G036082TAtanP6 = N3.frac (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c88a0f37bbfa8ecc
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (94684280219 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (94684280219 : Int) * (8925476203751273351601513281513847186603068004389230172692510162114971931592713136880666017263506343525120301537826067314013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (845102289964001905001104995971307339545069673652702991616907393912199120066244149630891484741928526192816566896493299985642763557408847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanH0) = N3.frac (845102289964001905001104995971307339545069673652702991616907393912199120066244149630891484741928526192816566896493299985642763557408847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (94684280219 : Int) * (519199881512367830474428249074849114398323221274516821344540997685710135119839465427714419811855831565719420947738429398996469271761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) = N3.frac (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((845102289964001905001104995971307339545069673652702991616907393912199120066244149630891484741928526192816566896493299985642763557408847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanH0) - ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((845102289964001905001104995971307339545069673652702991616907393912199120066244149630891484741928526192816566896493299985642763557408847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (49160067070788633174841852049212541052834823466891093036015680170807608925695233090852874814172762814397843167346084003529529453919041387595659 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13281657721188273424703035132886178710853715908396134321120635366319960702371431908780606706739839586267733727851177042449597195805204591280100788806056682166371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanH0) + ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (13281657721188273424703035132886178710853715908396134321120635366319960702371431908780606706739839586267733727851177042449597195805204591280100788806056682166371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((23671070055 : Int) * 1099511627776 - (94684280219 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G036082TAtanUp - q11EdgeS005G036082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((13281657721188273424703035132886178710853715908396134321120635366319960702371431908780606706739839586267733727851177042449597195805204591280100788806056682166371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanH0) + ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G036082TAtanUp - q11EdgeS005G036082TAtanDown)) = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanH0) - ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G036082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanH0) + ((q11EdgeS005G036082TAtanDown * q11EdgeS005G036082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G036082TAtanUp - q11EdgeS005G036082TAtanDown)) = q11EdgeS005G036082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_40f7494e5de1e8bb : q11EdgeS005G036082TAtanShifted.lo = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_b2f2b214b24481a0 : q11EdgeS005G036082TAtanShifted.hi = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G036082TAtanShifted_exact : atanS q11EdgeS005G036082TAtanReduced = q11EdgeS005G036082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G036082TAtanReduced q11EdgeS005G036082TAtanRatio q11EdgeS005G036082TAtanIndex q11EdgeS005G036082TAtanSeries q11EdgeS005G036082TAtanShifted
    q11EdgeS005G036082TAtanIndex_exact q11EdgeS005G036082TAtanRatio_exact q11EdgeS005G036082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G036082TAtanShifted.lo = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40f7494e5de1e8bb
      have hBridge3 : q11EdgeS005G036082TAtanShifted.hi = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2f2b214b24481a0
      have hBridge4 : q11EdgeS005G036082TAtanSeries.lo = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2ec0da141456117
      have hBridge5 : q11EdgeS005G036082TAtanSeries.hi = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_557e7e170e8335e4
      have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS005G036082TAtanSeries.lo) = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS005G036082TAtanSeries.hi) = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt18 : (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS005G036082TAtanSeries.lo) = q11EdgeS005G036082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt21 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt22 : (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS005G036082TAtanSeries.hi) = q11EdgeS005G036082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS005G036082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_8de530cd997238d9 : q11EdgeS005G036082TAtanPositive.lo = N3.frac (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_849de05a1a7ee375 : q11EdgeS005G036082TAtanPositive.hi = N3.frac (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082TAtanPositive_exact : atanP q11EdgeS005G036082TAtanMagnitude = q11EdgeS005G036082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082TAtanMagnitude q11EdgeS005G036082TAtanReduced q11EdgeS005G036082TAtanShifted q11EdgeS005G036082TAtanPositive q11EdgeS005G036082TAtanReduced_exact q11EdgeS005G036082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G036082TAtanMagnitude = N3.frac (11612398861) (1000000000) := by simp only [q11EdgeS005G036082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082TAtanShifted.lo = N3.frac (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40f7494e5de1e8bb
  have hBridge3 : q11EdgeS005G036082TAtanShifted.hi = N3.frac (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2f2b214b24481a0
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (11612398861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13281657721328892588152019002948762758069749084638579924456978991810411427617756778755743049098158774680228723692071446561960957133530045344574329617678523144291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082TAtanShifted.hi) = N3.frac (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13281657721187932745438234567658277056819014865486638175794009811045221113707848212050751638774519975845271510604873265396447487443060131640985129849240644249501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082TAtanShifted.lo) = N3.frac (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082TAtanPositive.lo = N3.frac (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de530cd997238d9
  have hBridge46 : q11EdgeS005G036082TAtanPositive.hi = N3.frac (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_849de05a1a7ee375
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082TAtanShifted.hi) = q11EdgeS005G036082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082TAtanShifted.lo) = q11EdgeS005G036082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082TAtanValue_exact : atanI q11LiteralS005G036082T = q11EdgeS005G036082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G036082T q11EdgeS005G036082TAtanMagnitude q11EdgeS005G036082TAtanPositive q11EdgeS005G036082TAtanValue q11EdgeS005G036082TAtanMagnitude_exact q11EdgeS005G036082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G036082T = N3.frac (11612398861) (1000000000) := by simp only [q11LiteralS005G036082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082TAtanPositive.lo = N3.frac (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de530cd997238d9
  have hBridge3 : q11EdgeS005G036082TAtanPositive.hi = N3.frac (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_849de05a1a7ee375
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (11612398861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G036082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt10 : (1632657562243 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 525846361669593063176671478341935578021932060504533226102198676823226414532763868119569300479037185169687365244582896568905576519178267040311408237214316480112748749737951232 rfl
  have hInt11 : (4378947078729496912007929544761221270859959036605382123931511181219487202130241783563641984044178238297361520219481975873585589240369994571522104615112360259202908171282718057 : Int) * 1099511627776 < ((1632657562243 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2423151236984041147518211119530048498210040758775663842743298516694580522648207438374768725697369870007546448485935971403298249903009883561432262268054521919887251250262048767 rfl
  have hBridge12 : (rdn q11EdgeS005G036082TAtanPositive.lo) = N3.frac (1632657562243) 1099511627776 := root129_rdn_cert (1632657562243 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt14 : ((1632657562245 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 532990939897229162880778059059805759716492888767608126570292234315227963640871928763402506327607039838873044615708062038741252396078398723937342090922944185878453218101428223 rfl
  have hInt15 : (4378947078732185507655490550578480944699130131936354702787840592983681276652743587591247486975086581440912563932502037981394546350909298386015180932748010311199778074102030999 : Int) * 1099511627776 ≤ (1632657562245 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2416006658756405047814104538812178316515479930512588942275204959202578973540099377730935519848800015338360769114810805933462574026109751877806328414345894214121546781898571776 rfl
  have hBridge16 : (rup q11EdgeS005G036082TAtanPositive.hi) = N3.frac (1632657562245) 1099511627776 := root129_rup_cert (1632657562245 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G036082TAtanValue.lo = N3.frac (1632657562243) (1099511627776) := by simp only [q11EdgeS005G036082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G036082TAtanValue.hi = N3.frac (1632657562245) (1099511627776) := by simp only [q11EdgeS005G036082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1632657562243 : Int) * 1099511627776 = (1632657562243 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G036082TAtanPositive.lo) = q11EdgeS005G036082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1632657562245 : Int) * 1099511627776 = (1632657562245 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G036082TAtanPositive.hi) = q11EdgeS005G036082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G036082T : QI := ⟨((1632657562243 : Rat) / 549755813888), ((1632657562245 : Rat) / 549755813888)⟩
theorem q11EdgeS005G036082T_exact : smul 2 (atanI q11LiteralS005G036082T) = q11EdgeS005G036082T := by
  exact q11TFromAtan082_exact q11LiteralS005G036082T q11EdgeS005G036082TAtanValue q11EdgeS005G036082T q11EdgeS005G036082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G036082TAtanValue.lo = N3.frac (1632657562243) (1099511627776) := by simp only [q11EdgeS005G036082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G036082TAtanValue.hi = N3.frac (1632657562245) (1099511627776) := by simp only [q11EdgeS005G036082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G036082T.lo = N3.frac (1632657562243) (549755813888) := by simp only [q11EdgeS005G036082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G036082T.hi = N3.frac (1632657562245) (549755813888) := by simp only [q11EdgeS005G036082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1632657562243 : Int) * (549755813888 : Int) = (1632657562243 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G036082TAtanValue.lo) = N3.frac (1632657562243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1632657562243 : Int) * 549755813888 = (1632657562243 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G036082TAtanValue.lo) = q11EdgeS005G036082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1632657562245 : Int) * (549755813888 : Int) = (1632657562245 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G036082TAtanValue.hi) = N3.frac (1632657562245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1632657562245 : Int) * 549755813888 = (1632657562245 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G036082TAtanValue.hi) = q11EdgeS005G036082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
