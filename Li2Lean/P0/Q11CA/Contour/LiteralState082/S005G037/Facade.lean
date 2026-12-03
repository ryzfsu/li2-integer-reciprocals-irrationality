/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G037.Edges08_08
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

def q11EdgeS005G037082PE : List EV := [q11EdgeS005G037082P00, q11EdgeS005G037082P01, q11EdgeS005G037082P02, q11EdgeS005G037082P03, q11EdgeS005G037082P04, q11EdgeS005G037082P05, q11EdgeS005G037082P06, q11EdgeS005G037082P07, q11EdgeS005G037082P08]
def q11EdgeS005G037082FE : List EV := [q11EdgeS005G037082F00, q11EdgeS005G037082F01, q11EdgeS005G037082F02, q11EdgeS005G037082F03, q11EdgeS005G037082F04]
theorem q11EdgeS005G037082PE_exact : q11PEdges q11EdgeS005G037082X q11EdgeS005G037082Y = q11EdgeS005G037082PE := by
  change [edge (q11EdgeS005G037082X - pinnedEdge 0) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 1) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 2) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 3) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 4) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 5) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 6) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 7) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X - pinnedEdge 8) q11EdgeS005G037082Y] = q11EdgeS005G037082PE
  rw [q11EdgeS005G037082P00_exact, q11EdgeS005G037082P01_exact, q11EdgeS005G037082P02_exact, q11EdgeS005G037082P03_exact, q11EdgeS005G037082P04_exact, q11EdgeS005G037082P05_exact, q11EdgeS005G037082P06_exact, q11EdgeS005G037082P07_exact, q11EdgeS005G037082P08_exact]
  rfl
theorem q11EdgeS005G037082FE_exact : q11FEdges q11EdgeS005G037082X q11EdgeS005G037082Y = q11EdgeS005G037082FE := by
  change [edge (q11EdgeS005G037082X + frequencyEdge 0) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X + frequencyEdge 1) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X + frequencyEdge 2) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X + frequencyEdge 3) q11EdgeS005G037082Y, edge (q11EdgeS005G037082X + frequencyEdge 4) q11EdgeS005G037082Y] = q11EdgeS005G037082FE
  rw [q11EdgeS005G037082F00_exact, q11EdgeS005G037082F01_exact, q11EdgeS005G037082F02_exact, q11EdgeS005G037082F03_exact, q11EdgeS005G037082F04_exact]
  rfl
def q11EdgeS005G037082W : QI := ⟨((-265462338397195294129352906396647906666367873680847 : Rat) / 334631205083161856751697920000000000000000000000000), ((-88487446036368169081766494247894084449786298751921 : Rat) / 111543735027720618917232640000000000000000000000000)⟩
def q11EdgeS005G037082D : QI := ⟨((8887773587260249655430238915421005550849002531 : Rat) / 3426623540051577413137386700800000000000000000), ((2962591198125770880993676970405735627622532833 : Rat) / 1142207846683859137712462233600000000000000000)⟩
theorem q11EdgeS005G037082WCore_exact : q11WIcore q11EdgeS005G037082X q11EdgeS005G037082PE q11EdgeS005G037082FE q11EdgeS005G037082E0 q11EdgeS005G037082E2 q11LiteralS005G037082FS48 = q11EdgeS005G037082W := by
  exact q11WICore082_exact q11EdgeS005G037082X q11EdgeS005G037082PE q11EdgeS005G037082FE q11EdgeS005G037082E0 q11EdgeS005G037082E2 q11LiteralS005G037082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G037082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G037082X = (Li2Lean.P0.Q11Data.N3.frac (-116836676303473390351) (831065587905948005000)) := by unfold q11EdgeS005G037082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G037082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (154550185483) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (77275092773) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G037082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (721056213999) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (721056214001) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G037082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (792677026109) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (792677026111) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G037082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (209644089597) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (419288179195) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G037082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (862681438785) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (215670359697) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G037082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (867907438113) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (216976859529) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G037082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (856495160513) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (214123790133) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G037082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (415108501947) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (415108501949) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G037082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (790508126033) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (790508126035) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G037082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-293408487281) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-18338030455) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G037082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-801599655643) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-801599655641) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G037082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-129807976333) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-129807975389) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G037082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15954102121) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (510531268311) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G037082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1251807659483) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (625903829743) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G037082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (283237511349) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (283237511351) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G037082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (325292051757) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (20330753235) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G037082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-351035773405) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-351035773325) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G037082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((154550185483 : Int) * (1099511627776) - (790508126035) * (274877906944)) * (1099511627776) = (-172307384103) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (154550185483) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (790508126035) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-172307384103) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((77275092773 : Int) * (1099511627776) - (790508126033) * (137438953472)) * (1099511627776) = (-172307383849) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (77275092773) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (790508126033) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-172307383849) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-172307384103) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-172307383849) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((283237511349 : Int) * (68719476736) - (20330753235) * (1099511627776)) * (1099511627776) = (-42054540411) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (283237511349) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (20330753235) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-42054540411) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((283237511351 : Int) * (1099511627776) - (325292051757) * (1099511627776)) * (549755813888) = (-21027270203) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (283237511351) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (325292051757) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-21027270203) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-42054540411) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-21027270203) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-172307384103 : Int) * (1099511627776) + (-42054540411) * (1099511627776)) * (549755813888) = (-107180962257) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-172307384103) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (-42054540411) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-107180962257) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-172307383849 : Int) * (549755813888) + (-21027270203) * (1099511627776)) * (1099511627776) = (-214361924255) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-172307383849) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (-21027270203) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-214361924255) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-107180962257) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-214361924255) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (54464714369004208455680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-116836676303473390351 : Int) * (157148464642155793327314923)) * (54464714369004208455680000000000000000000000000) = (-18360704294983389719915722207092270738286507973) * (831065587905948005000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-116836676303473390351) (831065587905948005000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-18360704294983389719915722207092270738286507973) (54464714369004208455680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-116836676303473390351 : Int) * (1257187716482548928405104471)) * (435717714952033667645440000000000000000000000000) = (-146885634283374447430805275453717416988718359321) * (831065587905948005000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-116836676303473390351) (831065587905948005000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-146885634283374447430805275453717416988718359321) (435717714952033667645440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (831065587905948005000) := by decide +kernel
      have hN3W0077 : (-116836676303473390351 : Int) * 1 < (0 : Int) * (831065587905948005000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-116836676303473390351) (831065587905948005000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-18360704294983389719915722207092270738286507973) (54464714369004208455680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-146885634283374447430805275453717416988718359321) (435717714952033667645440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-293408487281 : Int) * (1099511627776) - (283237511351) * (549755813888)) * (1099511627776) = (-870054485913) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-293408487281) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (283237511351) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-870054485913) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-18338030455 : Int) * (1099511627776) - (283237511349) * (34359738368)) * (1099511627776) = (-870054485909) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-18338030455) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (283237511349) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-870054485909) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-870054485913) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-870054485909) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (54464714369004208455680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (27232357184502104227840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-18360704294983389719915722207092270738286507973 : Int) * (1099511627776) + (-870054485913) * (54464714369004208455680000000000000000000000000)) * (27232357184502104227840000000000000000000000000) = (-30729587218599282128464833701532595101198918049) * (54464714369004208455680000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-18360704294983389719915722207092270738286507973) (54464714369004208455680000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-870054485913) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-30729587218599282128464833701532595101198918049) (27232357184502104227840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-146885634283374447430805275453717416988718359321 : Int) * (1099511627776) + (-870054485909) * (435717714952033667645440000000000000000000000000)) * (435717714952033667645440000000000000000000000000) = (-491673395419510711914046910559327310787546484321) * (435717714952033667645440000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-146885634283374447430805275453717416988718359321) (435717714952033667645440000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-870054485909) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-491673395419510711914046910559327310787546484321) (435717714952033667645440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-30729587218599282128464833701532595101198918049) (27232357184502104227840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-491673395419510711914046910559327310787546484321) (435717714952033667645440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (27232357184502104227840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (27232357184502104227840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-30729587218599282128464833701532595101198918049 : Int) * (2000000000000000000000) + (1693147180559945309417) * (27232357184502104227840000000000000000000000000)) * (27232357184502104227840000000000000000000000000) = (-7675392825128728054833000101459868768414278049) * (27232357184502104227840000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-30729587218599282128464833701532595101198918049) (27232357184502104227840000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7675392825128728054833000101459868768414278049) (27232357184502104227840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-491673395419510711914046910559327310787546484321 : Int) * (1000000000000000000000) + (846573590279972654709) * (435717714952033667645440000000000000000000000000)) * (435717714952033667645440000000000000000000000000) = (-122806285123981846735719714100687672629169524321) * (435717714952033667645440000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-491673395419510711914046910559327310787546484321) (435717714952033667645440000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-122806285123981846735719714100687672629169524321) (435717714952033667645440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7675392825128728054833000101459868768414278049) (27232357184502104227840000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-122806285123981846735719714100687672629169524321) (435717714952033667645440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((154550185483 : Int) * (1099511627776) - (721056214001) * (274877906944)) * (1099511627776) = (-102855472069) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (154550185483) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (721056214001) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-102855472069) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((77275092773 : Int) * (1099511627776) - (721056213999) * (137438953472)) * (1099511627776) = (-102855471815) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (77275092773) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (721056213999) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-102855471815) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-102855472069) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-102855471815) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-102855472069)) * (103079215104000000000000) = (-719988304483) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-102855472069) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-102855471815)) * (20615843020800000000000) = (-143997660541) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-102855471815) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((721056213999 : Int) * (1099511627776) - (792677026111) * (1099511627776)) * (68719476736) = (-4476300757) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (721056213999) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (792677026111) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4476300757) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((721056214001 : Int) * (1099511627776) - (792677026109) * (1099511627776)) * (274877906944) = (-17905203027) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (721056214001) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (792677026109) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-17905203027) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4476300757) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-17905203027) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-4476300757)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-4476300757) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-17905203027)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-17905203027) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((792677026109 : Int) * (549755813888) - (419288179195) * (1099511627776)) * (1099511627776) = (-45899332281) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (792677026109) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (419288179195) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-45899332281) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((792677026111 : Int) * (274877906944) - (209644089597) * (1099511627776)) * (1099511627776) = (-45899332277) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (792677026111) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (209644089597) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-45899332277) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-45899332281) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-45899332277) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-45899332281)) * (5497558138880000000000) = (-65913066802766951031) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-45899332281) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-65913066802766951031) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-45899332277)) * (16492674416640000000000) = (-197739200391068428081) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-45899332277) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-197739200391068428081) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-65913066802766951031) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (-197739200391068428081) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((209644089597 : Int) * (274877906944) - (215670359697) * (274877906944)) * (68719476736) = (-1506567525) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (209644089597) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (215670359697) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-1506567525) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((419288179195 : Int) * (1099511627776) - (862681438785) * (549755813888)) * (1099511627776) = (-24105080395) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (419288179195) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (862681438785) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-24105080395) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1506567525) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-24105080395) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-1506567525)) * (343597383680000000000) = (-4156903729773300943) * (375000000000) * (68719476736) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1506567525) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-4156903729773300943) (343597383680000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-24105080395)) * (82463372083200000000000) = (-997656894938653091791) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-24105080395) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-997656894938653091791) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4156903729773300943) (343597383680000000000)), (Li2Lean.P0.Q11Data.N3.frac (-997656894938653091791) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((862681438785 : Int) * (274877906944) - (216976859529) * (1099511627776)) * (1099511627776) = (-5225999331) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (862681438785) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (216976859529) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-5225999331) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((215670359697 : Int) * (1099511627776) - (867907438113) * (274877906944)) * (1099511627776) = (-5225999325) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (215670359697) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (867907438113) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5225999325) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5225999331) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5225999325) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-5225999331)) * (2748779069440000000000) = (-9088158880644304349) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5225999331) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-9088158880644304349) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-5225999325)) * (109951162777600000000) = (-363526354808405467) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5225999325) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-363526354808405467) (109951162777600000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9088158880644304349) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (-363526354808405467) (109951162777600000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((867907438113 : Int) * (274877906944) - (214123790133) * (1099511627776)) * (1099511627776) = (11412277581) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (867907438113) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (214123790133) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (11412277581) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((216976859529 : Int) * (1099511627776) - (856495160513) * (274877906944)) * (1099511627776) = (11412277603) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (216976859529) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (856495160513) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (11412277603) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11412277581) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (11412277603) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (11412277581)) * (34359738368000000000000) = (305904965155012558837) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11412277581) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (305904965155012558837) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (11412277603)) * (103079215104000000000000) = (917714897234161110193) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11412277603) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (917714897234161110193) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (305904965155012558837) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (917714897234161110193) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((856495160513 : Int) * (549755813888) - (415108501949) * (1099511627776)) * (1099511627776) = (26278156615) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (856495160513) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (415108501949) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (26278156615) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((214123790133 : Int) * (549755813888) - (415108501947) * (274877906944)) * (549755813888) = (13139078319) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (214123790133) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (415108501947) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (13139078319) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26278156615) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (13139078319) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (26278156615)) * (20615843020800000000000) = (492715436525994368677) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26278156615) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (492715436525994368677) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (13139078319)) * (17179869184000000000000) = (410596197464370307227) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13139078319) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (410596197464370307227) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (492715436525994368677) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (410596197464370307227) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((415108501947 : Int) * (1099511627776) - (790508126035) * (549755813888)) * (1099511627776) = (39708877859) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (415108501947) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (790508126035) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39708877859) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((415108501949 : Int) * (1099511627776) - (790508126033) * (549755813888)) * (1099511627776) = (39708877865) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (415108501949) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (790508126033) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39708877865) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39708877859) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (39708877865) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (39708877859)) * (103079215104000000000000) = (3722707299241541122141) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (39708877859) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3722707299241541122141) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (39708877865)) * (20615843020800000000000) = (744541459960808224427) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (39708877865) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (744541459960808224427) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3722707299241541122141) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (744541459960808224427) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-801599655643 : Int) * (34359738368) - (-18338030455) * (1099511627776)) * (1099511627776) = (-214782681083) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-801599655643) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-18338030455) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-214782681083) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-801599655641 : Int) * (549755813888) - (-293408487281) * (1099511627776)) * (1099511627776) = (-214782681079) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-801599655641) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-293408487281) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-214782681079) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-214782681083) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-214782681079) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-214782681083)) * (206158430208000000000000) = (-31338756453607899356653) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-214782681083) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-31338756453607899356653) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-214782681079)) * (206158430208000000000000) = (-31338756453024262793489) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-214782681079) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-31338756453024262793489) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31338756453607899356653) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-31338756453024262793489) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0620 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((-129807976333 : Int) * (1099511627776) - (-801599655641) * (1099511627776)) * (274877906944) = (167947919827) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (-129807976333) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-801599655641) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (167947919827) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((-129807975389 : Int) * (1099511627776) - (-801599655643) * (1099511627776)) * (549755813888) = (335895840127) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (-129807975389) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-801599655643) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (335895840127) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (167947919827) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (335895840127) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (167947919827)) * (82463372083200000000000) = (10951525716583420428487) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (167947919827) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10951525716583420428487) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (335895840127)) * (164926744166400000000000) = (21903051464010162222787) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (335895840127) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (21903051464010162222787) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10951525716583420428487) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (21903051464010162222787) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((15954102121 : Int) * (1099511627776) - (-129807975389) * (17179869184)) * (1099511627776) = (1150870511133) * (17179869184) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (15954102121) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (-129807975389) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1150870511133) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((510531268311 : Int) * (1099511627776) - (-129807976333) * (549755813888)) * (1099511627776) = (1150870512955) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (510531268311) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-129807976333) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1150870512955) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1150870511133) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1150870512955) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1150870511133)) * (549755813888000000000000) = (2565495902129169731337) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1150870511133) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2565495902129169731337) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1150870512955)) * (109951162777600000000000) = (513099181238146624099) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1150870512955) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (513099181238146624099) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2565495902129169731337) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (513099181238146624099) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0708 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((1251807659483 : Int) * (549755813888) - (510531268311) * (549755813888)) * (137438953472) = (185319097793) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (1251807659483) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (510531268311) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (185319097793) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((625903829743 : Int) * (17179869184) - (15954102121) * (274877906944)) * (274877906944) = (370638195807) * (274877906944) * (17179869184) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (625903829743) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (15954102121) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (370638195807) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (185319097793) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (370638195807) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (185319097793)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (185319097793) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (370638195807)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (370638195807) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-107180962257 : Int) * (435717714952033667645440000000000000000000000000) - (-122806285123981846735719714100687672629169524321) * (549755813888)) * (435717714952033667645440000000000000000000000000) = (37858308620191059239430034301607777609638274321) * (549755813888) * (435717714952033667645440000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-107180962257) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-122806285123981846735719714100687672629169524321) (435717714952033667645440000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (37858308620191059239430034301607777609638274321) (435717714952033667645440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (27232357184502104227840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (54464714369004208455680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-214361924255 : Int) * (27232357184502104227840000000000000000000000000) - (-7675392825128728054833000101459868768414278049) * (1099511627776)) * (54464714369004208455680000000000000000000000000) = (4732288600113268283045757531251208026330509223) * (1099511627776) * (27232357184502104227840000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-214361924255) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-7675392825128728054833000101459868768414278049) (27232357184502104227840000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4732288600113268283045757531251208026330509223) (54464714369004208455680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37858308620191059239430034301607777609638274321) (435717714952033667645440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4732288600113268283045757531251208026330509223) (54464714369004208455680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-719988304483) * (1)) * (103079215104000000000000) = (-719988304483) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (20615843020800000000000) + (-143997660541) * (1)) * (20615843020800000000000) = (-143997660541) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-719988304483 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-719988304483) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-143997660541 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (-143997660541) * (20615843020800000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-719988304483 : Int) * (5497558138880000000000) + (-65913066802766951031) * (103079215104000000000000)) * (412316860416000000000000) = (-4943480013087474545257) * (103079215104000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-719988304483) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-65913066802766951031) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4943480013087474545257) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-143997660541 : Int) * (16492674416640000000000) + (-197739200391068428081) * (20615843020800000000000)) * (27487790694400000000000) = (-329565334177110927523) * (20615843020800000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-143997660541) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-197739200391068428081) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-329565334177110927523) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4943480013087474545257) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-329565334177110927523) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-4943480013087474545257 : Int) * (343597383680000000000) + (-4156903729773300943) * (412316860416000000000000)) * (412316860416000000000000) = (-9931764488815435676857) * (412316860416000000000000) * (343597383680000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-4943480013087474545257) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4156903729773300943) (343597383680000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9931764488815435676857) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-329565334177110927523 : Int) * (82463372083200000000000) + (-997656894938653091791) * (27487790694400000000000)) * (2061584302080000000000) = (-49658822436749646859) * (27487790694400000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-329565334177110927523) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-997656894938653091791) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-49658822436749646859) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9931764488815435676857) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-49658822436749646859) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-9931764488815435676857 : Int) * (2748779069440000000000) + (-9088158880644304349) * (412316860416000000000000)) * (412316860416000000000000) = (-11294988320912081329207) * (412316860416000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-9931764488815435676857) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-9088158880644304349) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11294988320912081329207) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (109951162777600000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-49658822436749646859 : Int) * (109951162777600000000) + (-363526354808405467) * (2061584302080000000000)) * (8246337208320000000000) = (-225899766357628997461) * (2061584302080000000000) * (109951162777600000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-49658822436749646859) (2061584302080000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-363526354808405467) (109951162777600000000)) = (Li2Lean.P0.Q11Data.N3.frac (-225899766357628997461) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11294988320912081329207) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-225899766357628997461) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-11294988320912081329207 : Int) * (34359738368000000000000) + (305904965155012558837) * (412316860416000000000000)) * (412316860416000000000000) = (-7624128739051930623163) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-11294988320912081329207) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (305904965155012558837) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7624128739051930623163) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-225899766357628997461 : Int) * (103079215104000000000000) + (917714897234161110193) * (8246337208320000000000)) * (206158430208000000000000) = (-3812064364472402716139) * (8246337208320000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-225899766357628997461) (8246337208320000000000)) + (Li2Lean.P0.Q11Data.N3.frac (917714897234161110193) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3812064364472402716139) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7624128739051930623163) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3812064364472402716139) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-7624128739051930623163 : Int) * (20615843020800000000000) + (492715436525994368677) * (412316860416000000000000)) * (412316860416000000000000) = (2230179991467956750377) * (412316860416000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-7624128739051930623163) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (492715436525994368677) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2230179991467956750377) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-3812064364472402716139 : Int) * (17179869184000000000000) + (410596197464370307227) * (206158430208000000000000)) * (41231686041600000000000) = (223018001020008194117) * (206158430208000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-3812064364472402716139) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (410596197464370307227) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (223018001020008194117) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2230179991467956750377) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (223018001020008194117) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((2230179991467956750377 : Int) * (103079215104000000000000) + (3722707299241541122141) * (412316860416000000000000)) * (412316860416000000000000) = (17121009188434121238941) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (2230179991467956750377) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3722707299241541122141) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17121009188434121238941) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((223018001020008194117 : Int) * (20615843020800000000000) + (744541459960808224427) * (41231686041600000000000)) * (13743895347200000000000) = (570700306980541547657) * (41231686041600000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (223018001020008194117) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (744541459960808224427) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (570700306980541547657) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17121009188434121238941) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (570700306980541547657) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (17121009188434121238941)) * (206158430208000000000000) = (17121009188434121238941) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17121009188434121238941) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17121009188434121238941) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (570700306980541547657)) * (6871947673600000000000) = (570700306980541547657) * (1) * (13743895347200000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (570700306980541547657) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (570700306980541547657) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17121009188434121238941) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (570700306980541547657) (6871947673600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (435717714952033667645440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (6971483439232538682327040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((37858308620191059239430034301607777609638274321 : Int) * (6871947673600000000000) - (570700306980541547657) * (435717714952033667645440000000000000000000000000)) * (6971483439232538682327040000000000000000000000000) = (26766402108983750268182344994582383300843248511) * (435717714952033667645440000000000000000000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (37858308620191059239430034301607777609638274321) (435717714952033667645440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (570700306980541547657) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (26766402108983750268182344994582383300843248511) (6971483439232538682327040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (54464714369004208455680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (41828900635395232093962240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((4732288600113268283045757531251208026330509223 : Int) * (206158430208000000000000) - (17121009188434121238941) * (54464714369004208455680000000000000000000000000)) * (41828900635395232093962240000000000000000000000000) = (160598434259758426115901883191912319225493192639) * (54464714369004208455680000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (4732288600113268283045757531251208026330509223) (54464714369004208455680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17121009188434121238941) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (160598434259758426115901883191912319225493192639) (41828900635395232093962240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26766402108983750268182344994582383300843248511) (6971483439232538682327040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (160598434259758426115901883191912319225493192639) (41828900635395232093962240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (-31338756453607899356653) * (1)) * (206158430208000000000000) = (-31338756453607899356653) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-31338756453607899356653) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-31338756453607899356653) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (-31338756453024262793489) * (1)) * (206158430208000000000000) = (-31338756453024262793489) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-31338756453024262793489) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-31338756453024262793489) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31338756453607899356653) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-31338756453024262793489) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-31338756453607899356653 : Int) * (82463372083200000000000) + (10951525716583420428487) * (206158430208000000000000)) * (137438953472000000000000) = (-2639961441432898856957) * (206158430208000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-31338756453607899356653) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (10951525716583420428487) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2639961441432898856957) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-31338756453024262793489 : Int) * (164926744166400000000000) + (21903051464010162222787) * (206158430208000000000000)) * (274877906944000000000000) = (-5279922830682080020007) * (206158430208000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-31338756453024262793489) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (21903051464010162222787) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5279922830682080020007) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2639961441432898856957) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5279922830682080020007) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((-2639961441432898856957 : Int) * (549755813888000000000000) + (2565495902129169731337) * (137438953472000000000000)) * (549755813888000000000000) = (-7994349863602425696491) * (137438953472000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (-2639961441432898856957) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2565495902129169731337) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7994349863602425696491) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((-5279922830682080020007 : Int) * (109951162777600000000000) + (513099181238146624099) * (274877906944000000000000)) * (549755813888000000000000) = (-7994349755173426919519) * (274877906944000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (-5279922830682080020007) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (513099181238146624099) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7994349755173426919519) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7994349863602425696491) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7994349755173426919519) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((-7994349863602425696491 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (-7994349863602425696491) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (-7994349863602425696491) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-7994349863602425696491) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((-7994349755173426919519 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (-7994349755173426919519) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (-7994349755173426919519) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-7994349755173426919519) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7994349863602425696491) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7994349755173426919519) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (6971483439232538682327040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (111543735027720618917232640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((26766402108983750268182344994582383300843248511 : Int) * (549755813888000000000000) - (-7994349755173426919519) * (6971483439232538682327040000000000000000000000000)) * (111543735027720618917232640000000000000000000000000) = (2050290993120931298637417529533565596093521273051) * (6971483439232538682327040000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (26766402108983750268182344994582383300843248511) (6971483439232538682327040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-7994349755173426919519) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2050290993120931298637417529533565596093521273051) (111543735027720618917232640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (41828900635395232093962240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (334631205083161856751697920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((160598434259758426115901883191912319225493192639 : Int) * (549755813888000000000000) - (-7994349863602425696491) * (41828900635395232093962240000000000000000000000000)) * (334631205083161856751697920000000000000000000000000) = (6150873218209355365187578660345179132750478744237) * (41828900635395232093962240000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (160598434259758426115901883191912319225493192639) (41828900635395232093962240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-7994349863602425696491) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6150873218209355365187578660345179132750478744237) (334631205083161856751697920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2050290993120931298637417529533565596093521273051) (111543735027720618917232640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6150873218209355365187578660345179132750478744237) (334631205083161856751697920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-351035773325) * (51539607552000000000000)) * (51539607552000000000000) = (20916815445034833314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-351035773325) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20916815445034833314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-351035773405) * (103079215104000000000000)) * (103079215104000000000000) = (41833630897654219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-351035773405) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41833630897654219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G037082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20916815445034833314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41833630897654219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20916815445034833314171)) * (25769803776000000000000) = (20916815445034833314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20916815445034833314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20916815445034833314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41833630897654219454039)) * (51539607552000000000000) = (41833630897654219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41833630897654219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41833630897654219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G037082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20916815445034833314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41833630897654219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (111543735027720618917232640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (334631205083161856751697920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((2050290993120931298637417529533565596093521273051 : Int) * (51539607552000000000000) - (41833630897654219454039) * (111543735027720618917232640000000000000000000000000)) * (334631205083161856751697920000000000000000000000000) = (-265462338397195294129352906396647906666367873680847) * (111543735027720618917232640000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (2050290993120931298637417529533565596093521273051) (111543735027720618917232640000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41833630897654219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-265462338397195294129352906396647906666367873680847) (334631205083161856751697920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (334631205083161856751697920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (111543735027720618917232640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((6150873218209355365187578660345179132750478744237 : Int) * (25769803776000000000000) - (20916815445034833314171) * (334631205083161856751697920000000000000000000000000)) * (111543735027720618917232640000000000000000000000000) = (-88487446036368169081766494247894084449786298751921) * (334631205083161856751697920000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (6150873218209355365187578660345179132750478744237) (334631205083161856751697920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20916815445034833314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-88487446036368169081766494247894084449786298751921) (111543735027720618917232640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G037082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-265462338397195294129352906396647906666367873680847) (334631205083161856751697920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-88487446036368169081766494247894084449786298751921) (111543735027720618917232640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G037082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-265462338397195294129352906396647906666367873680847) (334631205083161856751697920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-88487446036368169081766494247894084449786298751921) (111543735027720618917232640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G037082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G037082FS48.v))) q11EdgeS005G037082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082E0.g q11EdgeS005G037082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G037082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F00.g q11EdgeS005G037082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P00.g q11EdgeS005G037082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P01.g q11EdgeS005G037082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P02.g q11EdgeS005G037082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P03.g q11EdgeS005G037082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P04.g q11EdgeS005G037082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P05.g q11EdgeS005G037082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P06.g q11EdgeS005G037082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082P07.g q11EdgeS005G037082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F01.g q11EdgeS005G037082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F02.g q11EdgeS005G037082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F03.g q11EdgeS005G037082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G037082F04.g q11EdgeS005G037082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G037082FS48.v))) = q11EdgeS005G037082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G037082DCore_exact : q11DIcore q11EdgeS005G037082Xp q11EdgeS005G037082Yp q11EdgeS005G037082PE q11EdgeS005G037082FE q11EdgeS005G037082E0 q11EdgeS005G037082E2 q11LiteralS005G037082FS48 = q11EdgeS005G037082D := by
  refine q11DICore082_exact q11EdgeS005G037082Xp q11EdgeS005G037082Yp q11EdgeS005G037082PE q11EdgeS005G037082FE q11EdgeS005G037082E0 q11EdgeS005G037082E2 q11LiteralS005G037082FS48 q11EdgeGlobals082L11 q11EdgeS005G037082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G037082Xp = N3.frac (-26008624094085000) (166213117581189601) := by simp only [q11EdgeS005G037082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G037082Yp = N3.frac (-37776553926092418629) (33242623516237920200) := by simp only [q11EdgeS005G037082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G037082FS48.c0 = N3.frac (36103518340094149024684119642775414758183487560667001157796044978935763252049234513981283490603083592829249668359982224200452403722080383364001854269728927155392740055783150469189415822468148575904879019285624171724034422487462863179960702527966428804152243040797066040715365003089491634862460412681928661067961691358516312425321519413073785790671575932004898312908417808559603339497946201199253737027921302430825286669492798179945671968331591721387567094141442118867943913920090892549964822846923305195442812324297860581460653904137659772995597917291326291159419919588339334788651250789176320079005801867718042027017669178496649494258004945000490764716253552908974590091498093314715108634681723868889150942817235008173362586117743146220071299354967882687445358004212619880758457493311442570236065441811702895689332075277580801) (39078166654808718921257757064349386194388584559850831369363594272517391753363903016553795304791977031246476953788755153471565353759567584859516256142662806340088429459324845789815741608348661704643569680415700578196044136123844369885606394417451028227099291552861837116072709100348362469157533667362746366021212122805569764765038678438961950349457298234207164468987978422304920926501607432408972768231393286477514601481526724602445793856566442260699919579828185908916377174715936347234228784819409464537359511113510054898639030504325624349775498497966434399125073647470241316418801393294702462376678363549546387827673146018526580365103073526981056455361540169158217462835428628195057756694126789204491443876620501257470398186287350263992969329527412796373412643821944592855026747972440716032190610992356291954569332075277580801) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G037082FS48.c1 = N3.frac (-6260018447571650408412112128374712141165503766481436010244030233068998784459845260761448972354697823687268098421821058309639282904858297280026273224513835149215062445134610953318624521833115977135722605657085208846559592378029171027140467781054269193693712115368428947285708208583415703346119581661556365984788541449697830913841989133326027494539631479198644788179938632747382546964027425576159652195620103810803812953367770316955585716504771302943839555778307928915069059283123571396036187327741431421663685227057282636901919922883755298609885854952672426786338432513774618879717054280466525481759371488651170123989858303223919164723613261316187053199963379702627651921473660224539712674521211380754122529117018642179303978882252034420695317001442308171638675734623500259153068990529945656662228516637975436274175556828786201819395866978450401) (6495303909053044296598913443261227302790245635822489636237766613437174099206977734365366117783036227183605848549198427036504294250418229648609138622678275682321455410405271956451254122359765013582598055594363558617165266111944661993794368171167930611008147649840510862399177299820455600865023779337845041455429837781768766752285943530357248283490135575689066557399008198172543284688366570461081732076263807386570592167202781521695627162971713841377562042498297345708900159514120962386057829406415210191962931041864270893159886834010157587983122245497725634463811883620764276212996467046613326526395138434448498873622221329492055162756981727488394620418395889286542432320245163419889726819821397011895100947733146614673536772023186136248513069623469929264185773143414145250961017864393248007852652538077166818924758447755625580820645866978450401) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G037082FS48.s0 = N3.frac (14954566946838998440212548135209023782616547402605473938165628632181833248523753810692826056612034539109622536394657469095170403864226603328085801496324494483401660006860228114002792962374010145879049436255270149368970036626085453089654907345868031578632979312585529637774000508975399805546907658470569543591994339483120888607042396177849338601516837639393964651051001389779481515903209303434792922083740938840147334438141347937839678066883016996980248187282199365920041596255669279212464804162310979529292059725918207679057095970418991212493619137925391365387231806543379728237256965052864670817526223835664193894854948773061956297961958555573789623276409613689935463356914803271798168552862635196329682436527448585202165372981969384537737085457753632257215489087295968865103222602766753237931488209990232115701694402400000000) (39078166654808718921257757064349386194388584559850831369363594272517391753363903016553795304791977031246476953788755153471565353759567584859516256142662806340088429459324845789815741608348661704643569680415700578196044136123844369885606394417451028227099291552861837116072709100348362469157533667362746366021212122805569764765038678438961950349457298234207164468987978422304920926501607432408972768231393286477514601481526724602445793856566442260699919579828185908916377174715936347234228784819409464537359511113510054898639030504325624349775498497966434399125073647470241316418801393294702462376678363549546387827673146018526580365103073526981056455361540169158217462835428628195057756694126789204491443876620501257470398186287350263992969329527412796373412643821944592855026747972440716032190610992356291954569332075277580801) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G037082FS48.s1 = N3.frac (-1732380416370025213286483732714561487463915031423552622076459819744222786624798406690595728761879065636649634164545566926127846948951788293462688020858489550907043779523075034865592994012566186621008694455472334937535628557727272187465980558782713282580287961958092109404206213759722962313159206800750656281113152581453046091960070712631958602555200435918084076498599603305627917269347501311948598079648240967650415684417102319302423211039669522885413875763372111446742371774874113623817919071860206238892203391376825257745910036844219043349051635783810270295786901652034930729666901272331210676071569470246484231887278611868213794506693958864852427873908216875417365959267364623802508423427747769238895349095780325597749334015478388570999249973098953270256880853017104440023328861595081209571692617643286421392220483177939258170514222450000000) (6495303909053044296598913443261227302790245635822489636237766613437174099206977734365366117783036227183605848549198427036504294250418229648609138622678275682321455410405271956451254122359765013582598055594363558617165266111944661993794368171167930611008147649840510862399177299820455600865023779337845041455429837781768766752285943530357248283490135575689066557399008198172543284688366570461081732076263807386570592167202781521695627162971713841377562042498297345708900159514120962386057829406415210191962931041864270893159886834010157587983122245497725634463811883620764276212996467046613326526395138434448498873622221329492055162756981727488394620418395889286542432320245163419889726819821397011895100947733146614673536772023186136248513069623469929264185773143414145250961017864393248007852652538077166818924758447755625580820645866978450401) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G037082FS48.v.lo = N3.frac (-351035773405) (1099511627776) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G037082FS48.v.hi = N3.frac (-351035773325) (1099511627776) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G037082FS48.d.lo = N3.frac (18712230119) (1099511627776) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G037082FS48.d.hi = N3.frac (9356115529) (549755813888) := by simp only [q11LiteralS005G037082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G037082P00.g.lo = N3.frac (154550185483) (274877906944) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G037082P00.g.hi = N3.frac (77275092773) (137438953472) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G037082P00.l.lo = N3.frac (-1934131763899) (2199023255552) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G037082P00.l.hi = N3.frac (-1934131762611) (2199023255552) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G037082P00.a.lo = N3.frac (-1348290650667) (1099511627776) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G037082P00.a.hi = N3.frac (-1348290650665) (1099511627776) := by simp only [q11EdgeS005G037082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G037082PE.getD 0 dflt).g.lo = q11EdgeS005G037082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G037082PE.getD 0 dflt).g.lo = N3.frac (154550185483) (274877906944) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G037082PE.getD 0 dflt).g.hi = q11EdgeS005G037082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G037082PE.getD 0 dflt).g.hi = N3.frac (77275092773) (137438953472) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G037082PE.getD 0 dflt).l.lo = q11EdgeS005G037082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G037082PE.getD 0 dflt).l.lo = N3.frac (-1934131763899) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G037082PE.getD 0 dflt).l.hi = q11EdgeS005G037082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G037082PE.getD 0 dflt).l.hi = N3.frac (-1934131762611) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G037082PE.getD 0 dflt).a.lo = q11EdgeS005G037082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G037082PE.getD 0 dflt).a.lo = N3.frac (-1348290650667) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G037082PE.getD 0 dflt).a.hi = q11EdgeS005G037082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G037082PE.getD 0 dflt).a.hi = N3.frac (-1348290650665) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-26008624094085000 : Int) * 1 < (0 : Int) * 166213117581189601 := by decide +kernel
  have hBridge38 : q11EdgeS005G037082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-26008624094085000 : Int) * (-1934131762611 : Int) * (45688313867354365508498489344 : Int) = (6288013245272443018656991875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) = N3.frac (6288013245272443018656991875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-26008624094085000 : Int) * (-1934131763899 : Int) * (45688313867354365508498489344 : Int) = (6288013249459831497804676875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) = N3.frac (6288013249459831497804676875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (33242623516237920200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-37776553926092418629 : Int) * 1 < (0 : Int) * 33242623516237920200 := by decide +kernel
  have hBridge52 : q11EdgeS005G037082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-37776553926092418629 : Int) * (-1348290650665 : Int) * (7310130218776698481359758295040 : Int) = (10186754894578521486843595447657 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi) = N3.frac (10186754894578521486843595447657) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-37776553926092418629 : Int) * (-1348290650667 : Int) * (36550651093883492406798791475200 : Int) = (50933774472968160542070162075543 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo) = N3.frac (50933774472968160542070162075543) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((6288013245272443018656991875 : Int) * 7310130218776698481359758295040 + (10186754894578521486843595447657 : Int) * 45688313867354365508498489344) * (7310130218776698481359758295040 : Int) = (11192837013822112369828714147657 : Int) * 45688313867354365508498489344 * 7310130218776698481359758295040 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) = N3.frac (11192837013822112369828714147657) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((6288013249459831497804676875 : Int) * 36550651093883492406798791475200 + (50933774472968160542070162075543 : Int) * 45688313867354365508498489344) * (36550651093883492406798791475200 : Int) = (55964185072536025740313903575543 : Int) * 45688313867354365508498489344 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) = N3.frac (55964185072536025740313903575543) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G037082P01.g.lo = N3.frac (721056213999) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G037082P01.g.hi = N3.frac (721056214001) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G037082P01.l.lo = N3.frac (-1378350915337) (2199023255552) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G037082P01.l.hi = N3.frac (-1378350915335) (2199023255552) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G037082P01.a.lo = N3.frac (-1435263549515) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G037082P01.a.hi = N3.frac (-1435263549513) (1099511627776) := by simp only [q11EdgeS005G037082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G037082PE.getD 1 dflt).g.lo = q11EdgeS005G037082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G037082PE.getD 1 dflt).g.lo = N3.frac (721056213999) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G037082PE.getD 1 dflt).g.hi = q11EdgeS005G037082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G037082PE.getD 1 dflt).g.hi = N3.frac (721056214001) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G037082PE.getD 1 dflt).l.lo = q11EdgeS005G037082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G037082PE.getD 1 dflt).l.lo = N3.frac (-1378350915337) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G037082PE.getD 1 dflt).l.hi = q11EdgeS005G037082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G037082PE.getD 1 dflt).l.hi = N3.frac (-1378350915335) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G037082PE.getD 1 dflt).a.lo = q11EdgeS005G037082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G037082PE.getD 1 dflt).a.lo = N3.frac (-1435263549515) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G037082PE.getD 1 dflt).a.hi = q11EdgeS005G037082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G037082PE.getD 1 dflt).a.hi = N3.frac (-1435263549513) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-26008624094085000 : Int) * (-1378350915335 : Int) * (45688313867354365508498489344 : Int) = (4481126353335749363661684375 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) = N3.frac (4481126353335749363661684375) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-26008624094085000 : Int) * (-1378350915337 : Int) * (45688313867354365508498489344 : Int) = (4481126353342251519685205625 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) = N3.frac (4481126353342251519685205625) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-37776553926092418629 : Int) * (-1435263549513 : Int) * (36550651093883492406798791475200 : Int) = (54219310876332660627537665077677 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi) = N3.frac (54219310876332660627537665077677) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (252073455819886154529646837760 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-37776553926092418629 : Int) * (-1435263549515 : Int) * (252073455819886154529646837760 : Int) = (373926281906263543002688620103 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo) = N3.frac (373926281906263543002688620103) (252073455819886154529646837760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((4481126353335749363661684375 : Int) * 36550651093883492406798791475200 + (54219310876332660627537665077677 : Int) * 45688313867354365508498489344) * (36550651093883492406798791475200 : Int) = (57804211959001260118467012577677 : Int) * 45688313867354365508498489344 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) = N3.frac (57804211959001260118467012577677) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (252073455819886154529646837760 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((4481126353342251519685205625 : Int) * 252073455819886154529646837760 + (373926281906263543002688620103 : Int) * 45688313867354365508498489344) * (7310130218776698481359758295040 : Int) = (11560842391816402990227602882987 : Int) * 45688313867354365508498489344 * 252073455819886154529646837760 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) = N3.frac (11560842391816402990227602882987) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G037082P02.g.lo = N3.frac (792677026109) (1099511627776) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G037082P02.g.hi = N3.frac (792677026111) (1099511627776) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G037082P02.l.lo = N3.frac (-463982482227) (1099511627776) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G037082P02.l.hi = N3.frac (-231991241113) (549755813888) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G037082P02.a.lo = N3.frac (-745134133765) (549755813888) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G037082P02.a.hi = N3.frac (-186283533441) (137438953472) := by simp only [q11EdgeS005G037082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G037082PE.getD 2 dflt).g.lo = q11EdgeS005G037082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G037082PE.getD 2 dflt).g.lo = N3.frac (792677026109) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G037082PE.getD 2 dflt).g.hi = q11EdgeS005G037082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G037082PE.getD 2 dflt).g.hi = N3.frac (792677026111) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G037082PE.getD 2 dflt).l.lo = q11EdgeS005G037082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G037082PE.getD 2 dflt).l.lo = N3.frac (-463982482227) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G037082PE.getD 2 dflt).l.hi = q11EdgeS005G037082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G037082PE.getD 2 dflt).l.hi = N3.frac (-231991241113) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G037082PE.getD 2 dflt).a.lo = q11EdgeS005G037082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G037082PE.getD 2 dflt).a.lo = N3.frac (-745134133765) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G037082PE.getD 2 dflt).a.hi = q11EdgeS005G037082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G037082PE.getD 2 dflt).a.hi = N3.frac (-186283533441) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-26008624094085000 : Int) * (-231991241113 : Int) * (11422078466838591377124622336 : Int) = (754221622903531804014575625 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) = N3.frac (754221622903531804014575625) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-26008624094085000 : Int) * (-463982482227 : Int) * (22844156933677182754249244672 : Int) = (1508443245810314686040911875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) = N3.frac (1508443245810314686040911875) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-37776553926092418629 : Int) * (-186283533441 : Int) * (4568831386735436550849848934400 : Int) = (7037149946576976908131892872389 : Int) * 33242623516237920200 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi) = N3.frac (7037149946576976908131892872389) (4568831386735436550849848934400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-37776553926092418629 : Int) * (-745134133765 : Int) * (3655065109388349240679879147520 : Int) = (5629719957269136837290732781637 : Int) * 33242623516237920200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo) = N3.frac (5629719957269136837290732781637) (3655065109388349240679879147520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((754221622903531804014575625 : Int) * 4568831386735436550849848934400 + (7037149946576976908131892872389 : Int) * 11422078466838591377124622336) * (4568831386735436550849848934400 : Int) = (7338838595738389629737723122389 : Int) * 11422078466838591377124622336 * 4568831386735436550849848934400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) = N3.frac (7338838595738389629737723122389) (4568831386735436550849848934400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((1508443245810314686040911875 : Int) * 3655065109388349240679879147520 + (5629719957269136837290732781637 : Int) * 22844156933677182754249244672) * (3655065109388349240679879147520 : Int) = (5871070876598787187057278681637 : Int) * 22844156933677182754249244672 * 3655065109388349240679879147520 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) = N3.frac (5871070876598787187057278681637) (3655065109388349240679879147520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G037082P03.g.lo = N3.frac (209644089597) (274877906944) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G037082P03.g.hi = N3.frac (419288179195) (549755813888) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G037082P03.l.lo = N3.frac (-275569872177) (1099511627776) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G037082P03.l.hi = N3.frac (-17223117011) (68719476736) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G037082P03.a.lo = N3.frac (-1528019805641) (1099511627776) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G037082P03.a.hi = N3.frac (-1528019805639) (1099511627776) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G037082PE.getD 3 dflt).g.lo = q11EdgeS005G037082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G037082PE.getD 3 dflt).g.lo = N3.frac (209644089597) (274877906944) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G037082PE.getD 3 dflt).g.hi = q11EdgeS005G037082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G037082PE.getD 3 dflt).g.hi = N3.frac (419288179195) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G037082PE.getD 3 dflt).l.lo = q11EdgeS005G037082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G037082PE.getD 3 dflt).l.lo = N3.frac (-275569872177) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G037082PE.getD 3 dflt).l.hi = q11EdgeS005G037082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G037082PE.getD 3 dflt).l.hi = N3.frac (-17223117011) (68719476736) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G037082PE.getD 3 dflt).a.lo = q11EdgeS005G037082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G037082PE.getD 3 dflt).a.lo = N3.frac (-1528019805641) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G037082PE.getD 3 dflt).a.hi = q11EdgeS005G037082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G037082PE.getD 3 dflt).a.hi = N3.frac (-1528019805639) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-26008624094085000 : Int) * (-17223117011 : Int) * (1427759808354823922140577792 : Int) = (55993697008442478497491875 : Int) * 166213117581189601 * 68719476736 := by decide +kernel
  have hBridge191 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) = N3.frac (55993697008442478497491875) (1427759808354823922140577792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-26008624094085000 : Int) * (-275569872177 : Int) * (22844156933677182754249244672 : Int) = (895899152138330733971630625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) = N3.frac (895899152138330733971630625) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-37776553926092418629 : Int) * (-1528019805639 : Int) * (36550651093883492406798791475200 : Int) = (57723322587858939884236002848931 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi) = N3.frac (57723322587858939884236002848931) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-37776553926092418629 : Int) * (-1528019805641 : Int) * (36550651093883492406798791475200 : Int) = (57723322587934492992088187686189 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo) = N3.frac (57723322587934492992088187686189) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (1427759808354823922140577792 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((55993697008442478497491875 : Int) * 36550651093883492406798791475200 + (57723322587858939884236002848931 : Int) * 1427759808354823922140577792) * (36550651093883492406798791475200 : Int) = (59156761231275067333771794848931 : Int) * 1427759808354823922140577792 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) = N3.frac (59156761231275067333771794848931) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((895899152138330733971630625 : Int) * 36550651093883492406798791475200 + (57723322587934492992088187686189 : Int) * 22844156933677182754249244672) * (36550651093883492406798791475200 : Int) = (59156761231355822166442796686189 : Int) * 22844156933677182754249244672 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) = N3.frac (59156761231355822166442796686189) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G037082P04.g.lo = N3.frac (862681438785) (1099511627776) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G037082P04.g.hi = N3.frac (215670359697) (274877906944) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G037082P04.l.lo = N3.frac (-227910389611) (2199023255552) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G037082P04.l.hi = N3.frac (-28488798701) (274877906944) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G037082P04.a.lo = N3.frac (-1555475832363) (1099511627776) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G037082P04.a.hi = N3.frac (-1555475832361) (1099511627776) := by simp only [q11EdgeS005G037082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G037082PE.getD 4 dflt).g.lo = q11EdgeS005G037082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G037082PE.getD 4 dflt).g.lo = N3.frac (862681438785) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G037082PE.getD 4 dflt).g.hi = q11EdgeS005G037082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G037082PE.getD 4 dflt).g.hi = N3.frac (215670359697) (274877906944) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G037082PE.getD 4 dflt).l.lo = q11EdgeS005G037082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G037082PE.getD 4 dflt).l.lo = N3.frac (-227910389611) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G037082PE.getD 4 dflt).l.hi = q11EdgeS005G037082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G037082PE.getD 4 dflt).l.hi = N3.frac (-28488798701) (274877906944) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G037082PE.getD 4 dflt).a.lo = q11EdgeS005G037082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G037082PE.getD 4 dflt).a.lo = N3.frac (-1555475832363) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G037082PE.getD 4 dflt).a.hi = q11EdgeS005G037082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G037082PE.getD 4 dflt).a.hi = N3.frac (-1555475832361) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (196932387359286058226286592 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-26008624094085000 : Int) * (-28488798701 : Int) * (196932387359286058226286592 : Int) = (3193769208217095042170625 : Int) * 166213117581189601 * 274877906944 := by decide +kernel
  have hBridge239 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) = N3.frac (3193769208217095042170625) (196932387359286058226286592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-26008624094085000 : Int) * (-227910389611 : Int) * (45688313867354365508498489344 : Int) = (740954456316119283818866875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) = N3.frac (740954456316119283818866875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-37776553926092418629 : Int) * (-1555475832361 : Int) * (36550651093883492406798791475200 : Int) = (58760516661918807343155437453069 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi) = N3.frac (58760516661918807343155437453069) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-37776553926092418629 : Int) * (-1555475832363 : Int) * (36550651093883492406798791475200 : Int) = (58760516661994360451007622290327 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo) = N3.frac (58760516661994360451007622290327) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (196932387359286058226286592 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((3193769208217095042170625 : Int) * 36550651093883492406798791475200 + (58760516661918807343155437453069 : Int) * 196932387359286058226286592) * (36550651093883492406798791475200 : Int) = (59353280226963900182982305453069 : Int) * 196932387359286058226286592 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) = N3.frac (59353280226963900182982305453069) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((740954456316119283818866875 : Int) * 36550651093883492406798791475200 + (58760516661994360451007622290327 : Int) * 45688313867354365508498489344) * (36550651093883492406798791475200 : Int) = (59353280227047255878062715790327 : Int) * 45688313867354365508498489344 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) = N3.frac (59353280227047255878062715790327) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G037082P05.g.lo = N3.frac (867907438113) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G037082P05.g.hi = N3.frac (216976859529) (274877906944) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G037082P05.l.lo = N3.frac (27377915307) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G037082P05.l.hi = N3.frac (6844478827) (274877906944) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G037082P05.a.lo = N3.frac (-1576318709231) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G037082P05.a.hi = N3.frac (-1576318709229) (1099511627776) := by simp only [q11EdgeS005G037082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G037082PE.getD 5 dflt).g.lo = q11EdgeS005G037082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G037082PE.getD 5 dflt).g.lo = N3.frac (867907438113) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G037082PE.getD 5 dflt).g.hi = q11EdgeS005G037082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G037082PE.getD 5 dflt).g.hi = N3.frac (216976859529) (274877906944) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G037082PE.getD 5 dflt).l.lo = q11EdgeS005G037082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G037082PE.getD 5 dflt).l.lo = N3.frac (27377915307) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G037082PE.getD 5 dflt).l.hi = q11EdgeS005G037082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G037082PE.getD 5 dflt).l.hi = N3.frac (6844478827) (274877906944) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G037082PE.getD 5 dflt).a.lo = q11EdgeS005G037082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G037082PE.getD 5 dflt).a.lo = N3.frac (-1576318709231) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G037082PE.getD 5 dflt).a.hi = q11EdgeS005G037082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G037082PE.getD 5 dflt).a.hi = N3.frac (-1576318709229) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-26008624094085000 : Int) * (6844478827 : Int) * (5711039233419295688562311168 : Int) = (-22251934616420854804786875 : Int) * 166213117581189601 * 274877906944 := by decide +kernel
  have hBridge287 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) = N3.frac (-22251934616420854804786875) (5711039233419295688562311168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-26008624094085000 : Int) * (27377915307 : Int) * (22844156933677182754249244672 : Int) = (-89007738462432341207386875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) = N3.frac (-89007738462432341207386875) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-37776553926092418629 : Int) * (-1576318709229 : Int) * (36550651093883492406798791475200 : Int) = (59547888723897713597027993827041 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi) = N3.frac (59547888723897713597027993827041) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-37776553926092418629 : Int) * (-1576318709231 : Int) * (36550651093883492406798791475200 : Int) = (59547888723973266704880178664299 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo) = N3.frac (59547888723973266704880178664299) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-22251934616420854804786875 : Int) * 36550651093883492406798791475200 + (59547888723897713597027993827041 : Int) * 5711039233419295688562311168) * (36550651093883492406798791475200 : Int) = (59405476342352620126277357827041 : Int) * 5711039233419295688562311168 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) = N3.frac (59405476342352620126277357827041) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-89007738462432341207386875 : Int) * 36550651093883492406798791475200 + (59547888723973266704880178664299 : Int) * 22844156933677182754249244672) * (36550651093883492406798791475200 : Int) = (59405476342433374958948359664299 : Int) * 22844156933677182754249244672 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) = N3.frac (59405476342433374958948359664299) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G037082P06.g.lo = N3.frac (856495160513) (1099511627776) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G037082P06.g.hi = N3.frac (214123790133) (274877906944) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G037082P06.l.lo = N3.frac (305744546063) (2199023255552) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G037082P06.l.hi = N3.frac (305744546095) (2199023255552) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G037082P06.a.lo = N3.frac (-99541879305) (68719476736) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G037082P06.a.hi = N3.frac (-796335034439) (549755813888) := by simp only [q11EdgeS005G037082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G037082PE.getD 6 dflt).g.lo = q11EdgeS005G037082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G037082PE.getD 6 dflt).g.lo = N3.frac (856495160513) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G037082PE.getD 6 dflt).g.hi = q11EdgeS005G037082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G037082PE.getD 6 dflt).g.hi = N3.frac (214123790133) (274877906944) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G037082PE.getD 6 dflt).l.lo = q11EdgeS005G037082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G037082PE.getD 6 dflt).l.lo = N3.frac (305744546063) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G037082PE.getD 6 dflt).l.hi = q11EdgeS005G037082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G037082PE.getD 6 dflt).l.hi = N3.frac (305744546095) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G037082PE.getD 6 dflt).a.lo = q11EdgeS005G037082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G037082PE.getD 6 dflt).a.lo = N3.frac (-99541879305) (68719476736) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G037082PE.getD 6 dflt).a.hi = q11EdgeS005G037082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G037082PE.getD 6 dflt).a.hi = N3.frac (-796335034439) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-26008624094085000 : Int) * (305744546095 : Int) * (45688313867354365508498489344 : Int) = (-993999371025187362418509375 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) = N3.frac (-993999371025187362418509375) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-26008624094085000 : Int) * (305744546063 : Int) * (45688313867354365508498489344 : Int) = (-993999370921152866042169375 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) = N3.frac (-993999370921152866042169375) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-37776553926092418629 : Int) * (-796335034439 : Int) * (18275325546941746203399395737600 : Int) = (30082793371721546849621520164131 : Int) * 33242623516237920200 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi) = N3.frac (30082793371721546849621520164131) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (456883138673543655084984893440 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-37776553926092418629 : Int) * (-99541879305 : Int) * (456883138673543655084984893440 : Int) = (752069834293983085088690314569 : Int) * 33242623516237920200 * 68719476736 := by decide +kernel
  have hBridge350 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo) = N3.frac (752069834293983085088690314569) (456883138673543655084984893440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-993999371025187362418509375 : Int) * 18275325546941746203399395737600 + (30082793371721546849621520164131 : Int) * 45688313867354365508498489344) * (18275325546941746203399395737600 : Int) = (29685193623311471904654116414131 : Int) * 45688313867354365508498489344 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) = N3.frac (29685193623311471904654116414131) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (456883138673543655084984893440 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (456883138673543655084984893440 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-993999370921152866042169375 : Int) * 456883138673543655084984893440 + (752069834293983085088690314569 : Int) * 45688313867354365508498489344) * (456883138673543655084984893440 : Int) = (742129840584771556428268620819 : Int) * 45688313867354365508498489344 * 456883138673543655084984893440 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) = N3.frac (742129840584771556428268620819) (456883138673543655084984893440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G037082P07.g.lo = N3.frac (415108501947) (549755813888) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G037082P07.g.hi = N3.frac (415108501949) (549755813888) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G037082P07.l.lo = N3.frac (8302374321) (34359738368) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G037082P07.l.hi = N3.frac (531351956547) (2199023255552) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G037082P07.a.lo = N3.frac (-802917570435) (549755813888) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G037082P07.a.hi = N3.frac (-401458785217) (274877906944) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G037082PE.getD 7 dflt).g.lo = q11EdgeS005G037082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G037082PE.getD 7 dflt).g.lo = N3.frac (415108501947) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G037082PE.getD 7 dflt).g.hi = q11EdgeS005G037082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G037082PE.getD 7 dflt).g.hi = N3.frac (415108501949) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G037082PE.getD 7 dflt).l.lo = q11EdgeS005G037082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G037082PE.getD 7 dflt).l.lo = N3.frac (8302374321) (34359738368) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G037082PE.getD 7 dflt).l.hi = q11EdgeS005G037082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G037082PE.getD 7 dflt).l.hi = N3.frac (531351956547) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G037082PE.getD 7 dflt).a.lo = q11EdgeS005G037082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G037082PE.getD 7 dflt).a.lo = N3.frac (-802917570435) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G037082PE.getD 7 dflt).a.hi = q11EdgeS005G037082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G037082PE.getD 7 dflt).a.hi = N3.frac (-401458785217) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-26008624094085000 : Int) * (531351956547 : Int) * (45688313867354365508498489344 : Int) = (-1727466662435938769965561875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) = N3.frac (-1727466662435938769965561875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (713879904177411961070288896 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-26008624094085000 : Int) * (8302374321 : Int) * (713879904177411961070288896 : Int) = (-26991666600409148998910625 : Int) * 166213117581189601 * 34359738368 := by decide +kernel
  have hBridge388 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) = N3.frac (-26991666600409148998910625) (713879904177411961070288896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-37776553926092418629 : Int) * (-401458785217 : Int) * (9137662773470873101699697868800 : Int) = (15165729448853554382471760607493 : Int) * 33242623516237920200 * 274877906944 := by decide +kernel
  have hBridge393 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi) = N3.frac (15165729448853554382471760607493) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-37776553926092418629 : Int) * (-802917570435 : Int) * (3655065109388349240679879147520 : Int) = (6066291779548977063773922726723 : Int) * 33242623516237920200 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo) = N3.frac (6066291779548977063773922726723) (3655065109388349240679879147520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1727466662435938769965561875 : Int) * 9137662773470873101699697868800 + (15165729448853554382471760607493 : Int) * 45688313867354365508498489344) * (9137662773470873101699697868800 : Int) = (14820236116366366628478648232493 : Int) * 45688313867354365508498489344 * 9137662773470873101699697868800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) = N3.frac (14820236116366366628478648232493) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (713879904177411961070288896 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-26991666600409148998910625 : Int) * 3655065109388349240679879147520 + (6066291779548977063773922726723 : Int) * 713879904177411961070288896) * (3655065109388349240679879147520 : Int) = (5928094446554882220899500326723 : Int) * 713879904177411961070288896 * 3655065109388349240679879147520 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) = N3.frac (5928094446554882220899500326723) (3655065109388349240679879147520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G037082P08.g.lo = N3.frac (790508126033) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G037082P08.g.hi = N3.frac (790508126035) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G037082P08.l.lo = N3.frac (736188051137) (2199023255552) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G037082P08.l.hi = N3.frac (736188051139) (2199023255552) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G037082P08.a.lo = N3.frac (-1616659688425) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G037082P08.a.hi = N3.frac (-1616659688423) (1099511627776) := by simp only [q11EdgeS005G037082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G037082PE.getD 8 dflt).g.lo = q11EdgeS005G037082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G037082PE.getD 8 dflt).g.lo = N3.frac (790508126033) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G037082PE.getD 8 dflt).g.hi = q11EdgeS005G037082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G037082PE.getD 8 dflt).g.hi = N3.frac (790508126035) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G037082PE.getD 8 dflt).l.lo = q11EdgeS005G037082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G037082PE.getD 8 dflt).l.lo = N3.frac (736188051137) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G037082PE.getD 8 dflt).l.hi = q11EdgeS005G037082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G037082PE.getD 8 dflt).l.hi = N3.frac (736188051139) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G037082PE.getD 8 dflt).a.lo = q11EdgeS005G037082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G037082PE.getD 8 dflt).a.lo = N3.frac (-1616659688425) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G037082PE.getD 8 dflt).a.hi = q11EdgeS005G037082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G037082PE.getD 8 dflt).a.hi = N3.frac (-1616659688423) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-26008624094085000 : Int) * (736188051139 : Int) * (45688313867354365508498489344 : Int) = (-2393404785578909440926601875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) = N3.frac (-2393404785578909440926601875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-26008624094085000 : Int) * (736188051137 : Int) * (45688313867354365508498489344 : Int) = (-2393404785572407284903080625 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) = N3.frac (-2393404785572407284903080625) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-37776553926092418629 : Int) * (-1616659688423 : Int) * (2811588545683345569753753190400 : Int) = (4697833223065478990050893910159 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi) = N3.frac (4697833223065478990050893910159) (2811588545683345569753753190400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-37776553926092418629 : Int) * (-1616659688425 : Int) * (1462026043755339696271951659008 : Int) = (2442873275997071199140552226773 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo) = N3.frac (2442873275997071199140552226773) (1462026043755339696271951659008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-2393404785578909440926601875 : Int) * 2811588545683345569753753190400 + (4697833223065478990050893910159 : Int) * 45688313867354365508498489344) * (36550651093883492406798791475200 : Int) = (59157108071388099317920339332067 : Int) * 45688313867354365508498489344 * 2811588545683345569753753190400 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi)) = N3.frac (59157108071388099317920339332067) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-2393404785572407284903080625 : Int) * 1462026043755339696271951659008 + (2442873275997071199140552226773 : Int) * 45688313867354365508498489344) * (1462026043755339696271951659008 : Int) = (2366284322858754166023653646773 : Int) * 45688313867354365508498489344 * 1462026043755339696271951659008 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo)) = N3.frac (2366284322858754166023653646773) (1462026043755339696271951659008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G037082F00.g.lo = N3.frac (-293408487281) (549755813888) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G037082F00.g.hi = N3.frac (-18338030455) (34359738368) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G037082F00.l.lo = N3.frac (-2094567837375) (2199023255552) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G037082F00.l.hi = N3.frac (-2094567837373) (2199023255552) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G037082F00.a.lo = N3.frac (1318277976849) (1099511627776) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G037082F00.a.hi = N3.frac (1318277976851) (1099511627776) := by simp only [q11EdgeS005G037082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G037082FE.getD 0 dflt).g.lo = q11EdgeS005G037082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G037082FE.getD 0 dflt).g.lo = N3.frac (-293408487281) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G037082FE.getD 0 dflt).g.hi = q11EdgeS005G037082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G037082FE.getD 0 dflt).g.hi = N3.frac (-18338030455) (34359738368) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G037082FE.getD 0 dflt).l.lo = q11EdgeS005G037082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G037082FE.getD 0 dflt).l.lo = N3.frac (-2094567837375) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G037082FE.getD 0 dflt).l.hi = q11EdgeS005G037082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G037082FE.getD 0 dflt).l.hi = N3.frac (-2094567837373) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G037082FE.getD 0 dflt).a.lo = q11EdgeS005G037082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G037082FE.getD 0 dflt).a.lo = N3.frac (1318277976849) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G037082FE.getD 0 dflt).a.hi = q11EdgeS005G037082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G037082FE.getD 0 dflt).a.hi = N3.frac (1318277976851) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-26008624094085000 : Int) * (-2094567837373 : Int) * (45688313867354365508498489344 : Int) = (6809603440224364966404838125 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) = N3.frac (6809603440224364966404838125) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (3514485682104181962192191488 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-26008624094085000 : Int) * (-2094567837375 : Int) * (3514485682104181962192191488 : Int) = (523815649248528240186796875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) = N3.frac (523815649248528240186796875) (3514485682104181962192191488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-37776553926092418629 : Int) * (1318277976851 : Int) * (36550651093883492406798791475200 : Int) = (-49799999082091814610287463157279 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi) = N3.frac (-49799999082091814610287463157279) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-37776553926092418629 : Int) * (1318277976849 : Int) * (36550651093883492406798791475200 : Int) = (-49799999082016261502435278320021 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo) = N3.frac (-49799999082016261502435278320021) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((6809603440224364966404838125 : Int) * 36550651093883492406798791475200 + (-49799999082091814610287463157279 : Int) * 45688313867354365508498489344) * (36550651093883492406798791475200 : Int) = (-44352316329912322637163592657279 : Int) * 45688313867354365508498489344 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) = N3.frac (-44352316329912322637163592657279) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (3514485682104181962192191488 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((523815649248528240186796875 : Int) * 36550651093883492406798791475200 + (-49799999082016261502435278320021 : Int) * 3514485682104181962192191488) * (36550651093883492406798791475200 : Int) = (-44352316329831567804492590820021 : Int) * 3514485682104181962192191488 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) = N3.frac (-44352316329831567804492590820021) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G037082F01.g.lo = N3.frac (-801599655643) (1099511627776) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G037082F01.g.hi = N3.frac (-801599655641) (1099511627776) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G037082F01.l.lo = N3.frac (686843804099) (2199023255552) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G037082F01.l.hi = N3.frac (686843804101) (2199023255552) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G037082F01.a.lo = N3.frac (25221008273) (17179869184) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G037082F01.a.hi = N3.frac (807072264737) (549755813888) := by simp only [q11EdgeS005G037082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G037082FE.getD 1 dflt).g.lo = q11EdgeS005G037082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G037082FE.getD 1 dflt).g.lo = N3.frac (-801599655643) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G037082FE.getD 1 dflt).g.hi = q11EdgeS005G037082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G037082FE.getD 1 dflt).g.hi = N3.frac (-801599655641) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G037082FE.getD 1 dflt).l.lo = q11EdgeS005G037082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G037082FE.getD 1 dflt).l.lo = N3.frac (686843804099) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G037082FE.getD 1 dflt).l.hi = q11EdgeS005G037082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G037082FE.getD 1 dflt).l.hi = N3.frac (686843804101) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G037082FE.getD 1 dflt).a.lo = q11EdgeS005G037082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G037082FE.getD 1 dflt).a.lo = N3.frac (25221008273) (17179869184) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G037082FE.getD 1 dflt).a.hi = q11EdgeS005G037082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G037082FE.getD 1 dflt).a.hi = N3.frac (807072264737) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (3514485682104181962192191488 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-26008624094085000 : Int) * (686843804101 : Int) * (3514485682104181962192191488 : Int) = (-171767906848214099354255625 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) = N3.frac (-171767906848214099354255625) (3514485682104181962192191488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-26008624094085000 : Int) * (686843804099 : Int) * (45688313867354365508498489344 : Int) = (-2232982789020281135581801875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) = N3.frac (-2232982789020281135581801875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-37776553926092418629 : Int) * (807072264737 : Int) * (18275325546941746203399395737600 : Int) = (-30488408931090817219672918585573 : Int) * 33242623516237920200 * 549755813888 := by decide +kernel
  have hBridge537 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi) = N3.frac (-30488408931090817219672918585573) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (571103923341929568856231116800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-37776553926092418629 : Int) * (25221008273 : Int) * (571103923341929568856231116800 : Int) = (-952762779095407520804588317717 : Int) * 33242623516237920200 * 17179869184 := by decide +kernel
  have hBridge542 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo) = N3.frac (-952762779095407520804588317717) (571103923341929568856231116800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (3514485682104181962192191488 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-171767906848214099354255625 : Int) * 18275325546941746203399395737600 + (-30488408931090817219672918585573 : Int) * 3514485682104181962192191488) * (18275325546941746203399395737600 : Int) = (-31381602046701530536315047835573 : Int) * 3514485682104181962192191488 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) = N3.frac (-31381602046701530536315047835573) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (571103923341929568856231116800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (1142207846683859137712462233600 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-2232982789020281135581801875 : Int) * 571103923341929568856231116800 + (-952762779095407520804588317717 : Int) * 45688313867354365508498489344) * (1142207846683859137712462233600 : Int) = (-1961350127916322069998721682309 : Int) * 45688313867354365508498489344 * 571103923341929568856231116800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) = N3.frac (-1961350127916322069998721682309) (1142207846683859137712462233600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G037082F02.g.lo = N3.frac (-129807976333) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G037082F02.g.hi = N3.frac (-129807975389) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G037082F02.l.lo = N3.frac (945771739201) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G037082F02.l.hi = N3.frac (1891543479201) (2199023255552) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G037082F02.a.lo = N3.frac (1661869347873) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G037082F02.a.hi = N3.frac (1661869347875) (1099511627776) := by simp only [q11EdgeS005G037082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G037082FE.getD 2 dflt).g.lo = q11EdgeS005G037082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G037082FE.getD 2 dflt).g.lo = N3.frac (-129807976333) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G037082FE.getD 2 dflt).g.hi = q11EdgeS005G037082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G037082FE.getD 2 dflt).g.hi = N3.frac (-129807975389) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G037082FE.getD 2 dflt).l.lo = q11EdgeS005G037082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G037082FE.getD 2 dflt).l.lo = N3.frac (945771739201) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G037082FE.getD 2 dflt).l.hi = q11EdgeS005G037082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G037082FE.getD 2 dflt).l.hi = N3.frac (1891543479201) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G037082FE.getD 2 dflt).a.lo = q11EdgeS005G037082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G037082FE.getD 2 dflt).a.lo = N3.frac (1661869347873) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G037082FE.getD 2 dflt).a.hi = q11EdgeS005G037082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G037082FE.getD 2 dflt).a.hi = N3.frac (1661869347875) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-26008624094085000 : Int) * (1891543479201 : Int) * (45688313867354365508498489344 : Int) = (-6149555413519562208078260625 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) = N3.frac (-6149555413519562208078260625) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-26008624094085000 : Int) * (945771739201 : Int) * (22844156933677182754249244672 : Int) = (-3074777705460975438340760625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) = N3.frac (-3074777705460975438340760625) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-37776553926092418629 : Int) * (1661869347875 : Int) * (1462026043755339696271951659008 : Int) = (-2511187881524799147758309262535 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi) = N3.frac (-2511187881524799147758309262535) (1462026043755339696271951659008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-37776553926092418629 : Int) * (1661869347873 : Int) * (36550651093883492406798791475200 : Int) = (-62779697038044425586105546726117 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo) = N3.frac (-62779697038044425586105546726117) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-6149555413519562208078260625 : Int) * 1462026043755339696271951659008 + (-2511187881524799147758309262535 : Int) * 45688313867354365508498489344) * (1462026043755339696271951659008 : Int) = (-2707973654757425138416813602535 : Int) * 45688313867354365508498489344 * 1462026043755339696271951659008 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) = N3.frac (-2707973654757425138416813602535) (1462026043755339696271951659008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-3074777705460975438340760625 : Int) * 36550651093883492406798791475200 + (-62779697038044425586105546726117 : Int) * 22844156933677182754249244672) * (2811588545683345569753753190400 : Int) = (-5207641643598614329803904902009 : Int) * 22844156933677182754249244672 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) = N3.frac (-5207641643598614329803904902009) (2811588545683345569753753190400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G037082F03.g.lo = N3.frac (15954102121) (17179869184) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G037082F03.g.hi = N3.frac (510531268311) (549755813888) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G037082F03.l.lo = N3.frac (2666614697153) (2199023255552) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G037082F03.l.hi = N3.frac (2666614697675) (2199023255552) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G037082F03.a.lo = N3.frac (420315497961) (274877906944) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G037082F03.a.hi = N3.frac (840630995923) (549755813888) := by simp only [q11EdgeS005G037082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G037082FE.getD 3 dflt).g.lo = q11EdgeS005G037082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G037082FE.getD 3 dflt).g.lo = N3.frac (15954102121) (17179869184) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G037082FE.getD 3 dflt).g.hi = q11EdgeS005G037082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G037082FE.getD 3 dflt).g.hi = N3.frac (510531268311) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G037082FE.getD 3 dflt).l.lo = q11EdgeS005G037082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G037082FE.getD 3 dflt).l.lo = N3.frac (2666614697153) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G037082FE.getD 3 dflt).l.hi = q11EdgeS005G037082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G037082FE.getD 3 dflt).l.hi = N3.frac (2666614697675) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G037082FE.getD 3 dflt).a.lo = q11EdgeS005G037082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G037082FE.getD 3 dflt).a.lo = N3.frac (420315497961) (274877906944) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G037082FE.getD 3 dflt).a.hi = q11EdgeS005G037082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G037082FE.getD 3 dflt).a.hi = N3.frac (840630995923) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-26008624094085000 : Int) * (2666614697675 : Int) * (45688313867354365508498489344 : Int) = (-8669372409448899128844046875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) = N3.frac (-8669372409448899128844046875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-26008624094085000 : Int) * (2666614697153 : Int) * (45688313867354365508498489344 : Int) = (-8669372407751836406705000625 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) = N3.frac (-8669372407751836406705000625) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-37776553926092418629 : Int) * (840630995923 : Int) * (18275325546941746203399395737600 : Int) = (-31756142149429985607836108249567 : Int) * 33242623516237920200 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi) = N3.frac (-31756142149429985607836108249567) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-37776553926092418629 : Int) * (420315497961 : Int) * (9137662773470873101699697868800 : Int) = (-15878071074696104526955007915469 : Int) * 33242623516237920200 * 274877906944 := by decide +kernel
  have hBridge638 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo) = N3.frac (-15878071074696104526955007915469) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (630183639549715386324117094400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-8669372409448899128844046875 : Int) * 18275325546941746203399395737600 + (-31756142149429985607836108249567 : Int) * 45688313867354365508498489344) * (630183639549715386324117094400 : Int) = (-1214616934938260181357714724123 : Int) * 45688313867354365508498489344 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) = N3.frac (-1214616934938260181357714724123) (630183639549715386324117094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-8669372407751836406705000625 : Int) * 9137662773470873101699697868800 + (-15878071074696104526955007915469 : Int) * 45688313867354365508498489344) * (9137662773470873101699697868800 : Int) = (-17611945556246471808296008040469 : Int) * 45688313867354365508498489344 * 9137662773470873101699697868800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) = N3.frac (-17611945556246471808296008040469) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G037082F04.g.lo = N3.frac (1251807659483) (549755813888) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G037082F04.g.hi = N3.frac (625903829743) (274877906944) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G037082F04.l.lo = N3.frac (3238840398827) (2199023255552) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G037082F04.l.hi = N3.frac (3238840398829) (2199023255552) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G037082F04.a.lo = N3.frac (1691770418653) (1099511627776) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G037082F04.a.hi = N3.frac (1691770418655) (1099511627776) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G037082FE.getD 4 dflt).g.lo = q11EdgeS005G037082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G037082FE.getD 4 dflt).g.lo = N3.frac (1251807659483) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G037082FE.getD 4 dflt).g.hi = q11EdgeS005G037082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G037082FE.getD 4 dflt).g.hi = N3.frac (625903829743) (274877906944) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G037082FE.getD 4 dflt).l.lo = q11EdgeS005G037082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G037082FE.getD 4 dflt).l.lo = N3.frac (3238840398827) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G037082FE.getD 4 dflt).l.hi = q11EdgeS005G037082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G037082FE.getD 4 dflt).l.hi = N3.frac (3238840398829) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G037082FE.getD 4 dflt).a.lo = q11EdgeS005G037082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G037082FE.getD 4 dflt).a.lo = N3.frac (1691770418653) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G037082FE.getD 4 dflt).a.hi = q11EdgeS005G037082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G037082FE.getD 4 dflt).a.hi = N3.frac (1691770418655) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-26008624094085000 : Int) * (3238840398829 : Int) * (45688313867354365508498489344 : Int) = (-10529722804234975027478308125 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) = N3.frac (-10529722804234975027478308125) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-26008624094085000 : Int) * (3238840398827 : Int) * (45688313867354365508498489344 : Int) = (-10529722804228472871454786875 : Int) * 166213117581189601 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) = N3.frac (-10529722804228472871454786875) (45688313867354365508498489344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-37776553926092418629 : Int) * (1691770418655 : Int) * (7310130218776698481359758295040 : Int) = (-12781851290177710998440970224799 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi) = N3.frac (-12781851290177710998440970224799) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-37776553926092418629 : Int) * (1691770418653 : Int) * (36550651093883492406798791475200 : Int) = (-63909256450813001884352666286737 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo) = N3.frac (-63909256450813001884352666286737) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-10529722804234975027478308125 : Int) * 7310130218776698481359758295040 + (-12781851290177710998440970224799 : Int) * 45688313867354365508498489344) * (7310130218776698481359758295040 : Int) = (-14466606938855307002837499524799 : Int) * 45688313867354365508498489344 * 7310130218776698481359758295040 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) = N3.frac (-14466606938855307002837499524799) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (45688313867354365508498489344 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (1260367279099430772648234188800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-10529722804228472871454786875 : Int) * 36550651093883492406798791475200 + (-63909256450813001884352666286737 : Int) * 45688313867354365508498489344) * (1260367279099430772648234188800 : Int) = (-2494242575661923454535051578853 : Int) * 45688313867354365508498489344 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) = N3.frac (-2494242575661923454535051578853) (1260367279099430772648234188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G037082E0.g.lo = N3.frac (283237511349) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G037082E0.g.hi = N3.frac (283237511351) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G037082E0.l.lo = N3.frac (-1777772288297) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G037082E0.l.hi = N3.frac (-1777772288295) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G037082E0.a.lo = N3.frac (-865224223635) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G037082E0.a.hi = N3.frac (-865224223631) (1099511627776) := by simp only [q11EdgeS005G037082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-26008624094085000 : Int) * (-1777772288295 : Int) * (22844156933677182754249244672 : Int) = (5779676396393245228029384375 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) = N3.frac (5779676396393245228029384375) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-26008624094085000 : Int) * (-1777772288297 : Int) * (22844156933677182754249244672 : Int) = (5779676396399747384052905625 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) = N3.frac (5779676396399747384052905625) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-37776553926092418629 : Int) * (-865224223631 : Int) * (36550651093883492406798791475200 : Int) = (32685189542157917861831566421899 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi) = N3.frac (32685189542157917861831566421899) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-37776553926092418629 : Int) * (-865224223635 : Int) * (7310130218776698481359758295040 : Int) = (6537037908461804815507187219283 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo) = N3.frac (6537037908461804815507187219283) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((5779676396393245228029384375 : Int) * 36550651093883492406798791475200 + (32685189542157917861831566421899 : Int) * 22844156933677182754249244672) * (36550651093883492406798791475200 : Int) = (41932671776387110226678581421899 : Int) * 22844156933677182754249244672 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) = N3.frac (41932671776387110226678581421899) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((5779676396399747384052905625 : Int) * 7310130218776698481359758295040 + (6537037908461804815507187219283 : Int) * 22844156933677182754249244672) * (7310130218776698481359758295040 : Int) = (8386534355309723978404117019283 : Int) * 22844156933677182754249244672 * 7310130218776698481359758295040 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) = N3.frac (8386534355309723978404117019283) (7310130218776698481359758295040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G037082E2.g.lo = N3.frac (325292051757) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G037082E2.g.hi = N3.frac (20330753235) (68719476736) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G037082E2.l.lo = N3.frac (839168128533) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G037082E2.l.hi = N3.frac (419584064267) (549755813888) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G037082E2.a.lo = N3.frac (-1655218193423) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G037082E2.a.hi = N3.frac (-1655218193421) (1099511627776) := by simp only [q11EdgeS005G037082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-26008624094085000 : Int) * (419584064267 : Int) * (11422078466838591377124622336 : Int) = (-1364100525423600661820086875 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) = N3.frac (-1364100525423600661820086875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-26008624094085000 : Int) * (839168128533 : Int) * (22844156933677182754249244672 : Int) = (-2728201050843950245628413125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) = N3.frac (-2728201050843950245628413125) (22844156933677182754249244672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-37776553926092418629 : Int) * (-1655218193421 : Int) * (2811588545683345569753753190400 : Int) = (4809879949478282916690601972293 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi) = N3.frac (4809879949478282916690601972293) (2811588545683345569753753190400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (33242623516237920200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-37776553926092418629 : Int) * (-1655218193423 : Int) * (36550651093883492406798791475200 : Int) = (62528439343293231024830010477067 : Int) * 33242623516237920200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo) = N3.frac (62528439343293231024830010477067) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-1364100525423600661820086875 : Int) * 2811588545683345569753753190400 + (4809879949478282916690601972293 : Int) * 11422078466838591377124622336) * (36550651093883492406798791475200 : Int) = (58163317661862155799153547639809 : Int) * 11422078466838591377124622336 * 2811588545683345569753753190400 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)) = N3.frac (58163317661862155799153547639809) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (22844156933677182754249244672 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-2728201050843950245628413125 : Int) * 36550651093883492406798791475200 + (62528439343293231024830010477067 : Int) * 22844156933677182754249244672) * (36550651093883492406798791475200 : Int) = (58163317661942910631824549477067 : Int) * 22844156933677182754249244672 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)) = N3.frac (58163317661942910631824549477067) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (731013021877669848135975829504 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((11192837013822112369828714147657 : Int) * 7310130218776698481359758295040 - (11560842391816402990227602882987 : Int) * 7310130218776698481359758295040) * (731013021877669848135975829504 : Int) = (-36800537799429062039888873533 : Int) * 7310130218776698481359758295040 * 7310130218776698481359758295040 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))) = N3.frac (-36800537799429062039888873533) (731013021877669848135975829504) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (630183639549715386324117094400 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((55964185072536025740313903575543 : Int) * 36550651093883492406798791475200 - (57804211959001260118467012577677 : Int) * 36550651093883492406798791475200) * (630183639549715386324117094400 : Int) = (-31724601490779903071605327623 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))) = N3.frac (-31724601490779903071605327623) (630183639549715386324117094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (731013021877669848135975829504 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (68532470801031548262747734016000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-36800537799429062039888873533 : Int) * (68532470801031548262747734016000000000000 : Int) = (-257603764596003434279222114731 : Int) * 93750000000 * 731013021877669848135975829504 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)))) = N3.frac (-257603764596003434279222114731) (68532470801031548262747734016000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (630183639549715386324117094400 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (19693238735928605822628659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-31724601490779903071605327623 : Int) * (19693238735928605822628659200000000000000 : Int) = (-74024070145153107167079097787 : Int) * 93750000000 * 630183639549715386324117094400 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)))) = N3.frac (-74024070145153107167079097787) (19693238735928605822628659200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (68532470801031548262747734016000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (68532470801031548262747734016000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 68532470801031548262747734016000000000000 + (-257603764596003434279222114731 : Int) * 1) * (68532470801031548262747734016000000000000 : Int) = (-257603764596003434279222114731 : Int) * 1 * 68532470801031548262747734016000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) = N3.frac (-257603764596003434279222114731) (68532470801031548262747734016000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (19693238735928605822628659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (19693238735928605822628659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 19693238735928605822628659200000000000000 + (-74024070145153107167079097787 : Int) * 1) * (19693238735928605822628659200000000000000 : Int) = (-74024070145153107167079097787 : Int) * 1 * 19693238735928605822628659200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) = N3.frac (-74024070145153107167079097787) (19693238735928605822628659200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((57804211959001260118467012577677 : Int) * 3655065109388349240679879147520 - (5871070876598787187057278681637 : Int) * 36550651093883492406798791475200) * (36550651093883492406798791475200 : Int) = (-906496806986611752105774238693 : Int) * 36550651093883492406798791475200 * 3655065109388349240679879147520 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))) = N3.frac (-906496806986611752105774238693) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((11560842391816402990227602882987 : Int) * 4568831386735436550849848934400 - (7338838595738389629737723122389 : Int) * 7310130218776698481359758295040) * (36550651093883492406798791475200 : Int) = (-906496806825102086763770564177 : Int) * 7310130218776698481359758295040 * 4568831386735436550849848934400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))) = N3.frac (-906496806825102086763770564177) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-906496806986611752105774238693 : Int) * (1 : Int) = (0 : Int) * 1 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-906496806825102086763770564177 : Int) * (1 : Int) = (0 : Int) * 1 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (68532470801031548262747734016000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (68532470801031548262747734016000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-257603764596003434279222114731 : Int) * 1 + (0 : Int) * 68532470801031548262747734016000000000000) * (68532470801031548262747734016000000000000 : Int) = (-257603764596003434279222114731 : Int) * 68532470801031548262747734016000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) = N3.frac (-257603764596003434279222114731) (68532470801031548262747734016000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (19693238735928605822628659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (19693238735928605822628659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-74024070145153107167079097787 : Int) * 1 + (0 : Int) * 19693238735928605822628659200000000000000) * (19693238735928605822628659200000000000000 : Int) = (-74024070145153107167079097787 : Int) * 19693238735928605822628659200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) = N3.frac (-74024070145153107167079097787) (19693238735928605822628659200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((7338838595738389629737723122389 : Int) * 36550651093883492406798791475200 - (59156761231355822166442796686189 : Int) * 4568831386735436550849848934400) * (36550651093883492406798791475200 : Int) = (-446052465448705128541011707077 : Int) * 4568831386735436550849848934400 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))) = N3.frac (-446052465448705128541011707077) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((5871070876598787187057278681637 : Int) * 36550651093883492406798791475200 - (59156761231275067333771794848931 : Int) * 3655065109388349240679879147520) * (36550651093883492406798791475200 : Int) = (-446052465287195463199008032561 : Int) * 3655065109388349240679879147520 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))) = N3.frac (-446052465287195463199008032561) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (548259766408252386101981872128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-446052465448705128541011707077 : Int) * (548259766408252386101981872128000000000000 : Int) = (-1921641415565633015020701302204628052481 : Int) * 15000000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)))) = N3.frac (-1921641415565633015020701302204628052481) (548259766408252386101981872128000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (548259766408252386101981872128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-446052465287195463199008032561 : Int) * (548259766408252386101981872128000000000000 : Int) = (-1921641414869832215840877888473271703933 : Int) * 15000000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)))) = N3.frac (-1921641414869832215840877888473271703933) (548259766408252386101981872128000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (68532470801031548262747734016000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (548259766408252386101981872128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (548259766408252386101981872128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-257603764596003434279222114731 : Int) * 548259766408252386101981872128000000000000 + (-1921641415565633015020701302204628052481 : Int) * 68532470801031548262747734016000000000000) * (548259766408252386101981872128000000000000 : Int) = (-1921641417626463131788728776438404970329 : Int) * 68532470801031548262747734016000000000000 * 548259766408252386101981872128000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) = N3.frac (-1921641417626463131788728776438404970329) (548259766408252386101981872128000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (19693238735928605822628659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (548259766408252386101981872128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-74024070145153107167079097787 : Int) * 548259766408252386101981872128000000000000 + (-1921641414869832215840877888473271703933 : Int) * 19693238735928605822628659200000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-48041035423266558217048509800118844658077 : Int) * 19693238735928605822628659200000000000000 * 548259766408252386101981872128000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) = N3.frac (-48041035423266558217048509800118844658077) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((59156761231275067333771794848931 : Int) * 36550651093883492406798791475200 - (59353280227047255878062715790327 : Int) * 36550651093883492406798791475200) * (9137662773470873101699697868800 : Int) = (-49129748943047136072730235349 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))) = N3.frac (-49129748943047136072730235349) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (228441569336771827542492446720 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((59156761231355822166442796686189 : Int) * 36550651093883492406798791475200 - (59353280226963900182982305453069 : Int) * 36550651093883492406798791475200) * (228441569336771827542492446720 : Int) = (-1228243722550487603371929793 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))) = N3.frac (-1228243722550487603371929793) (228441569336771827542492446720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (1142207846683859137712462233600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-49129748943047136072730235349 : Int) * (1142207846683859137712462233600000000000000 : Int) = (-3388955908633742283647630300404180755207 : Int) * 375000000000 * 9137662773470873101699697868800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)))) = N3.frac (-3388955908633742283647630300404180755207) (1142207846683859137712462233600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (228441569336771827542492446720 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (85665588501289435328434667520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-1228243722550487603371929793 : Int) * (85665588501289435328434667520000000000000 : Int) = (-254171692935275105148730573455970122497 : Int) * 375000000000 * 228441569336771827542492446720 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)))) = N3.frac (-254171692935275105148730573455970122497) (85665588501289435328434667520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (548259766408252386101981872128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (1142207846683859137712462233600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-1921641417626463131788728776438404970329 : Int) * 1142207846683859137712462233600000000000000 + (-3388955908633742283647630300404180755207 : Int) * 548259766408252386101981872128000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-88708506344266485698489783015810293320709 : Int) * 548259766408252386101981872128000000000000 * 1142207846683859137712462233600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) = N3.frac (-88708506344266485698489783015810293320709) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (85665588501289435328434667520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (4568831386735436550849848934400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-48041035423266558217048509800118844658077 : Int) * 85665588501289435328434667520000000000000 + (-254171692935275105148730573455970122497 : Int) * 13706494160206309652549546803200000000000000) * (4568831386735436550849848934400000000000000 : Int) = (-29569502097636858346948467184358021419199 : Int) * 13706494160206309652549546803200000000000000 * 85665588501289435328434667520000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) = N3.frac (-29569502097636858346948467184358021419199) (4568831386735436550849848934400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((59353280226963900182982305453069 : Int) * 36550651093883492406798791475200 - (59405476342433374958948359664299 : Int) * 36550651093883492406798791475200) * (3655065109388349240679879147520 : Int) = (-5219611546947477596605421123 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))) = N3.frac (-5219611546947477596605421123) (3655065109388349240679879147520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((59353280227047255878062715790327 : Int) * 36550651093883492406798791475200 - (59405476342352620126277357827041 : Int) * 36550651093883492406798791475200) * (18275325546941746203399395737600 : Int) = (-26098057652682124107321018357 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))) = N3.frac (-26098057652682124107321018357) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (27412988320412619305099093606400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-5219611546947477596605421123 : Int) * (27412988320412619305099093606400000000000 : Int) = (-27231151036998252057169748607381688951 : Int) * 7500000000 * 3655065109388349240679879147520 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)))) = N3.frac (-27231151036998252057169748607381688951) (27412988320412619305099093606400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (45688313867354365508498489344000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-26098057652682124107321018357 : Int) * (45688313867354365508498489344000000000000 : Int) = (-45385251585634023126377512746894998603 : Int) * 7500000000 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)))) = N3.frac (-45385251585634023126377512746894998603) (45688313867354365508498489344000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (27412988320412619305099093606400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (4568831386735436550849848934400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-88708506344266485698489783015810293320709 : Int) * 27412988320412619305099093606400000000000 + (-27231151036998252057169748607381688951 : Int) * 13706494160206309652549546803200000000000000) * (4568831386735436550849848934400000000000000 : Int) = (-34108027287588537242358219106500379265403 : Int) * 13706494160206309652549546803200000000000000 * 27412988320412619305099093606400000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) = N3.frac (-34108027287588537242358219106500379265403) (4568831386735436550849848934400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (4568831386735436550849848934400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (45688313867354365508498489344000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (4568831386735436550849848934400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-29569502097636858346948467184358021419199 : Int) * 45688313867354365508498489344000000000000 + (-45385251585634023126377512746894998603 : Int) * 4568831386735436550849848934400000000000000) * (4568831386735436550849848934400000000000000 : Int) = (-34108027256200260659586218459047521279499 : Int) * 4568831386735436550849848934400000000000000 * 45688313867354365508498489344000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) = N3.frac (-34108027256200260659586218459047521279499) (4568831386735436550849848934400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (456883138673543655084984893440 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((59405476342352620126277357827041 : Int) * 456883138673543655084984893440 - (742129840584771556428268620819 : Int) * 36550651093883492406798791475200) * (36550651093883492406798791475200 : Int) = (35089095570895612015868161521 : Int) * 36550651093883492406798791475200 * 456883138673543655084984893440 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))) = N3.frac (35089095570895612015868161521) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (1260367279099430772648234188800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((59405476342433374958948359664299 : Int) * 18275325546941746203399395737600 - (29685193623311471904654116414131 : Int) * 36550651093883492406798791475200) * (1260367279099430772648234188800 : Int) = (1209968821049349987590580553 : Int) * 36550651093883492406798791475200 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))) = N3.frac (1209968821049349987590580553) (1260367279099430772648234188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (1142207846683859137712462233600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (35089095570895612015868161521 : Int) * (1142207846683859137712462233600000000000000 : Int) = (940559715775434896871205148185637996217 : Int) * 93750000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)))) = N3.frac (940559715775434896871205148185637996217) (1142207846683859137712462233600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (1260367279099430772648234188800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (118159432415571634935771955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (1209968821049349987590580553 : Int) * (118159432415571634935771955200000000000000 : Int) = (97299281606499429473655088996507926643 : Int) * 93750000000 * 1260367279099430772648234188800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)))) = N3.frac (97299281606499429473655088996507926643) (118159432415571634935771955200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (4568831386735436550849848934400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (1142207846683859137712462233600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (913766277347087310169969786880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-34108027287588537242358219106500379265403 : Int) * 1142207846683859137712462233600000000000000 + (940559715775434896871205148185637996217 : Int) * 4568831386735436550849848934400000000000000) * (913766277347087310169969786880000000000000 : Int) = (-6069157684897359530974679702751565456107 : Int) * 4568831386735436550849848934400000000000000 * 1142207846683859137712462233600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) = N3.frac (-6069157684897359530974679702751565456107) (913766277347087310169969786880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (4568831386735436550849848934400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (118159432415571634935771955200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-34108027256200260659586218459047521279499 : Int) * 118159432415571634935771955200000000000000 + (97299281606499429473655088996507926643 : Int) * 4568831386735436550849848934400000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-91037365102246848159814665053547644347909 : Int) * 4568831386735436550849848934400000000000000 * 118159432415571634935771955200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) = N3.frac (-91037365102246848159814665053547644347909) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((29685193623311471904654116414131 : Int) * 3655065109388349240679879147520 - (5928094446554882220899500326723 : Int) * 18275325546941746203399395737600) * (4568831386735436550849848934400 : Int) = (11180347634265200039153695129 : Int) * 18275325546941746203399395737600 * 3655065109388349240679879147520 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))) = N3.frac (11180347634265200039153695129) (4568831386735436550849848934400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (456883138673543655084984893440 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((742129840584771556428268620819 : Int) * 9137662773470873101699697868800 - (14820236116366366628478648232493 : Int) * 456883138673543655084984893440) * (9137662773470873101699697868800 : Int) = (22360695329064500086724183887 : Int) * 456883138673543655084984893440 * 9137662773470873101699697868800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))) = N3.frac (22360695329064500086724183887) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (4568831386735436550849848934400 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (428327942506447176642173337600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (11180347634265200039153695129 : Int) * (428327942506447176642173337600000000000000 : Int) = (1048157590701182156036393718304596304871 : Int) * 93750000000 * 4568831386735436550849848934400 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)))) = N3.frac (1048157590701182156036393718304596304871) (428327942506447176642173337600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (856655885012894353284346675200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (22360695329064500086724183887 : Int) * (856655885012894353284346675200000000000000 : Int) = (2096315187077436187801327739319525816113 : Int) * 93750000000 * 9137662773470873101699697868800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)))) = N3.frac (2096315187077436187801327739319525816113) (856655885012894353284346675200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (913766277347087310169969786880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (428327942506447176642173337600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-6069157684897359530974679702751565456107 : Int) * 428327942506447176642173337600000000000000 + (1048157590701182156036393718304596304871 : Int) * 913766277347087310169969786880000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-57496322371022563971455596555526400085733 : Int) * 913766277347087310169969786880000000000000 * 428327942506447176642173337600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) = N3.frac (-57496322371022563971455596555526400085733) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (856655885012894353284346675200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-91037365102246848159814665053547644347909 : Int) * 856655885012894353284346675200000000000000 + (2096315187077436187801327739319525816113 : Int) * 13706494160206309652549546803200000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-57496322109007869154993421224435231290101 : Int) * 13706494160206309652549546803200000000000000 * 856655885012894353284346675200000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) = N3.frac (-57496322109007869154993421224435231290101) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((14820236116366366628478648232493 : Int) * 1462026043755339696271951659008 - (2366284322858754166023653646773 : Int) * 9137662773470873101699697868800) * (36550651093883492406798791475200 : Int) = (123836393996612363323251760647 : Int) * 9137662773470873101699697868800 * 1462026043755339696271951659008 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) = N3.frac (123836393996612363323251760647) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (3655065109388349240679879147520 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((5928094446554882220899500326723 : Int) * 36550651093883492406798791475200 - (59157108071388099317920339332067 : Int) * 3655065109388349240679879147520) * (36550651093883492406798791475200 : Int) = (123836394160722891074663935163 : Int) * 3655065109388349240679879147520 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) = N3.frac (123836394160722891074663935163) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (1142207846683859137712462233600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (123836393996612363323251760647 : Int) * (1142207846683859137712462233600000000000000 : Int) = (3869887312352857555852746732444332746451 : Int) * 93750000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo)))) = N3.frac (3869887312352857555852746732444332746451) (1142207846683859137712462233600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (3426623540051577413137386700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (123836394160722891074663935163 : Int) * (3426623540051577413137386700800000000000000 : Int) = (11609661952443934644089021030456586064837 : Int) * 93750000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi)))) = N3.frac (11609661952443934644089021030456586064837) (3426623540051577413137386700800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (1142207846683859137712462233600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-57496322371022563971455596555526400085733 : Int) * 1142207846683859137712462233600000000000000 + (3869887312352857555852746732444332746451 : Int) * 13706494160206309652549546803200000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-11057674622788273301222635766194407128321 : Int) * 13706494160206309652549546803200000000000000 * 1142207846683859137712462233600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))))) = N3.frac (-11057674622788273301222635766194407128321) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (3426623540051577413137386700800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-57496322109007869154993421224435231290101 : Int) * 3426623540051577413137386700800000000000000 + (11609661952443934644089021030456586064837 : Int) * 13706494160206309652549546803200000000000000) * (13706494160206309652549546803200000000000000 : Int) = (-11057674299232130578637337102608887030753 : Int) * 13706494160206309652549546803200000000000000 * 3426623540051577413137386700800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))))) = N3.frac (-11057674299232130578637337102608887030753) (13706494160206309652549546803200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-31381602046701530536315047835573 : Int) * 36550651093883492406798791475200 - (-44352316329831567804492590820021 : Int) * 18275325546941746203399395737600) * (1462026043755339696271951659008 : Int) = (-736435510542859730725500194045 : Int) * 18275325546941746203399395737600 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))) = N3.frac (-736435510542859730725500194045) (1462026043755339696271951659008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (1142207846683859137712462233600 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1961350127916322069998721682309 : Int) * 36550651093883492406798791475200 - (-44352316329912322637163592657279 : Int) * 1142207846683859137712462233600) * (36550651093883492406798791475200 : Int) = (-18410887763409983602795501176609 : Int) * 1142207846683859137712462233600 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))) = N3.frac (-18410887763409983602795501176609) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (54825976640825238610198187212800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-736435510542859730725500194045 : Int) * (54825976640825238610198187212800000000000 : Int) = (-21490534518258017058038271277361944957919 : Int) * 187500000000 * 1462026043755339696271951659008 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)))) = N3.frac (-21490534518258017058038271277361944957919) (54825976640825238610198187212800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (2284415693367718275424924467200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-18410887763409983602795501176609 : Int) * (2284415693367718275424924467200000000000000 : Int) = (-895438938252895465251763400786416245652573 : Int) * 187500000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)))) = N3.frac (-895438938252895465251763400786416245652573) (2284415693367718275424924467200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (54825976640825238610198187212800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (54825976640825238610198187212800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 54825976640825238610198187212800000000000 + (-21490534518258017058038271277361944957919 : Int) * 1) * (54825976640825238610198187212800000000000 : Int) = (-21490534518258017058038271277361944957919 : Int) * 1 * 54825976640825238610198187212800000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) = N3.frac (-21490534518258017058038271277361944957919) (54825976640825238610198187212800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (2284415693367718275424924467200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (2284415693367718275424924467200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 2284415693367718275424924467200000000000000 + (-895438938252895465251763400786416245652573 : Int) * 1) * (2284415693367718275424924467200000000000000 : Int) = (-895438938252895465251763400786416245652573 : Int) * 1 * 2284415693367718275424924467200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) = N3.frac (-895438938252895465251763400786416245652573) (2284415693367718275424924467200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (1142207846683859137712462233600 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-2707973654757425138416813602535 : Int) * 1142207846683859137712462233600 - (-1961350127916322069998721682309 : Int) * 1462026043755339696271951659008) * (36550651093883492406798791475200 : Int) = (-4936137275613322220461246229487 : Int) * 1462026043755339696271951659008 * 1142207846683859137712462233600 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))) = N3.frac (-4936137275613322220461246229487) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-5207641643598614329803904902009 : Int) * 18275325546941746203399395737600 - (-31381602046701530536315047835573 : Int) * 2811588545683345569753753190400) * (36550651093883492406798791475200 : Int) = (-4936137273378925214820668054971 : Int) * 2811588545683345569753753190400 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))) = N3.frac (-4936137273378925214820668054971) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (3655065109388349240679879147520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-4936137275613322220461246229487 : Int) * (3655065109388349240679879147520000000000000 : Int) = (-107291661943277205303773944291541277853649 : Int) * 300000000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)))) = N3.frac (-107291661943277205303773944291541277853649) (3655065109388349240679879147520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (10965195328165047722039637442560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-4936137273378925214820668054971 : Int) * (10965195328165047722039637442560000000000000 : Int) = (-321874985684131351844128101190505796795151 : Int) * 300000000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)))) = N3.frac (-321874985684131351844128101190505796795151) (10965195328165047722039637442560000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (54825976640825238610198187212800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (3655065109388349240679879147520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (10965195328165047722039637442560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-21490534518258017058038271277361944957919 : Int) * 3655065109388349240679879147520000000000000 + (-107291661943277205303773944291541277853649 : Int) * 54825976640825238610198187212800000000000) * (10965195328165047722039637442560000000000000 : Int) = (-4619981889481435027518976088347012825144747 : Int) * 54825976640825238610198187212800000000000 * 3655065109388349240679879147520000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))))) = N3.frac (-4619981889481435027518976088347012825144747) (10965195328165047722039637442560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (2284415693367718275424924467200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (10965195328165047722039637442560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (54825976640825238610198187212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-895438938252895465251763400786416245652573 : Int) * 10965195328165047722039637442560000000000000 + (-321874985684131351844128101190505796795151 : Int) * 2284415693367718275424924467200000000000000) * (54825976640825238610198187212800000000000000 : Int) = (-23099909446490147925262962124826518879637507 : Int) * 2284415693367718275424924467200000000000000 * 10965195328165047722039637442560000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))))) = N3.frac (-23099909446490147925262962124826518879637507) (54825976640825238610198187212800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (630183639549715386324117094400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (2811588545683345569753753190400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-1214616934938260181357714724123 : Int) * 2811588545683345569753753190400 - (-5207641643598614329803904902009 : Int) * 630183639549715386324117094400) * (36550651093883492406798791475200 : Int) = (-2748440859637104231296690273017 : Int) * 630183639549715386324117094400 * 2811588545683345569753753190400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo))) = N3.frac (-2748440859637104231296690273017) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-17611945556246471808296008040469 : Int) * 1462026043755339696271951659008 - (-2707973654757425138416813602535 : Int) * 9137662773470873101699697868800) * (36550651093883492406798791475200 : Int) = (-2748440856050258772763692098501 : Int) * 9137662773470873101699697868800 * 1462026043755339696271951659008 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi))) = N3.frac (-2748440856050258772763692098501) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (18275325546941746203399395737600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-2748440859637104231296690273017 : Int) * (18275325546941746203399395737600000000000000 : Int) = (-6126765517435787062367885663174060833013 : Int) * 500000000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)))) = N3.frac (-6126765517435787062367885663174060833013) (18275325546941746203399395737600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (18275325546941746203399395737600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-2748440856050258772763692098501 : Int) * (18275325546941746203399395737600000000000000 : Int) = (-6126765509440067964154238782566908195089 : Int) * 500000000000 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)))) = N3.frac (-6126765509440067964154238782566908195089) (18275325546941746203399395737600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (10965195328165047722039637442560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (18275325546941746203399395737600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-4619981889481435027518976088347012825144747 : Int) * 18275325546941746203399395737600000000000000 + (-6126765517435787062367885663174060833013 : Int) * 10965195328165047722039637442560000000000000) * (27412988320412619305099093606400000000000000 : Int) = (-11559144871979741249390992049362293154111387 : Int) * 10965195328165047722039637442560000000000000 * 18275325546941746203399395737600000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo))))) = N3.frac (-11559144871979741249390992049362293154111387) (27412988320412619305099093606400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (54825976640825238610198187212800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (18275325546941746203399395737600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-23099909446490147925262962124826518879637507 : Int) * 18275325546941746203399395737600000000000000 + (-6126765509440067964154238782566908195089 : Int) * 54825976640825238610198187212800000000000000) * (27412988320412619305099093606400000000000000 : Int) = (-11559144871509234064577712420587109802111387 : Int) * 54825976640825238610198187212800000000000000 * 18275325546941746203399395737600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi))))) = N3.frac (-11559144871509234064577712420587109802111387) (27412988320412619305099093606400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-14466606938855307002837499524799 : Int) * 9137662773470873101699697868800 - (-17611945556246471808296008040469 : Int) * 7310130218776698481359758295040) * (36550651093883492406798791475200 : Int) = (-1885252469290647781003465462119 : Int) * 7310130218776698481359758295040 * 9137662773470873101699697868800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo))) = N3.frac (-1885252469290647781003465462119) (36550651093883492406798791475200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (1260367279099430772648234188800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (630183639549715386324117094400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (1260367279099430772648234188800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-2494242575661923454535051578853 : Int) * 630183639549715386324117094400 - (-1214616934938260181357714724123 : Int) * 1260367279099430772648234188800) * (1260367279099430772648234188800 : Int) = (-65008705785403091819622130607 : Int) * 1260367279099430772648234188800 * 630183639549715386324117094400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi))) = N3.frac (-65008705785403091819622130607) (1260367279099430772648234188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1885252469290647781003465462119 : Int) * (1 : Int) = (0 : Int) * 1 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (1260367279099430772648234188800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-65008705785403091819622130607 : Int) * (1 : Int) = (0 : Int) * 1 * 1260367279099430772648234188800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-11559144871979741249390992049362293154111387 : Int) * 1 + (0 : Int) * 27412988320412619305099093606400000000000000) * (27412988320412619305099093606400000000000000 : Int) = (-11559144871979741249390992049362293154111387 : Int) * 27412988320412619305099093606400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo))))) = N3.frac (-11559144871979741249390992049362293154111387) (27412988320412619305099093606400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-11559144871509234064577712420587109802111387 : Int) * 1 + (0 : Int) * 27412988320412619305099093606400000000000000) * (27412988320412619305099093606400000000000000 : Int) = (-11559144871509234064577712420587109802111387 : Int) * 27412988320412619305099093606400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi))))) = N3.frac (-11559144871509234064577712420587109802111387) (27412988320412619305099093606400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1462026043755339696271951659008 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (114220784668385913771246223360 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((11192837013822112369828714147657 : Int) * 1462026043755339696271951659008 - (2366284322858754166023653646773 : Int) * 7310130218776698481359758295040) * (114220784668385913771246223360 : Int) = (-9977884382369663442024282597 : Int) * 7310130218776698481359758295040 * 1462026043755339696271951659008 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) = N3.frac (-9977884382369663442024282597) (114220784668385913771246223360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((55964185072536025740313903575543 : Int) * 36550651093883492406798791475200 - (59157108071388099317920339332067 : Int) * 36550651093883492406798791475200) * (9137662773470873101699697868800 : Int) = (-798230749713018394401608939131 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) = N3.frac (-798230749713018394401608939131) (9137662773470873101699697868800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (285551961670964784428115558400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((41932671776387110226678581421899 : Int) * 36550651093883492406798791475200 - (58163317661942910631824549477067 : Int) * 36550651093883492406798791475200) * (285551961670964784428115558400 : Int) = (-126801920980904690665202875431 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo))) = N3.frac (-126801920980904690665202875431) (285551961670964784428115558400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((8386534355309723978404117019283 : Int) * 36550651093883492406798791475200 - (58163317661862155799153547639809 : Int) * 7310130218776698481359758295040) * (18275325546941746203399395737600 : Int) = (-8115322942656767953566481271697 : Int) * 7310130218776698481359758295040 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi))) = N3.frac (-8115322942656767953566481271697) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (114220784668385913771246223360 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (285551961670964784428115558400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (571103923341929568856231116800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-9977884382369663442024282597 : Int) * 285551961670964784428115558400 + (-126801920980904690665202875431 : Int) * 114220784668385913771246223360) * (571103923341929568856231116800 : Int) = (-303493263873657698540527163847 : Int) * 114220784668385913771246223360 * 285551961670964784428115558400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)))) = N3.frac (-303493263873657698540527163847) (571103923341929568856231116800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (9137662773470873101699697868800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-798230749713018394401608939131 : Int) * 18275325546941746203399395737600 + (-8115322942656767953566481271697 : Int) * 9137662773470873101699697868800) * (18275325546941746203399395737600 : Int) = (-9711784442082804742369699149959 : Int) * 9137662773470873101699697868800 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)))) = N3.frac (-9711784442082804742369699149959) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2178588574760168338227200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-26008624094085000 : Int) * (157148464642155793327314923 : Int) * (2178588574760168338227200000000000000000 : Int) = (-817443068768087574785814115419275306091 : Int) * 166213117581189601 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-817443068768087574785814115419275306091) (2178588574760168338227200000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (17428708598081346705817600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-26008624094085000 : Int) * (1257187716482548928405104471 : Int) * (17428708598081346705817600000000000000000 : Int) = (-6539544546739144789150379559190431630807 : Int) * 166213117581189601 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-6539544546739144789150379559190431630807) (17428708598081346705817600000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (7310130218776698481359758295040 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-44352316329912322637163592657279 : Int) * 7310130218776698481359758295040 - (8386534355309723978404117019283 : Int) * 36550651093883492406798791475200) * (18275325546941746203399395737600 : Int) = (-43142494053230471264592088876847 : Int) * 36550651093883492406798791475200 * 7310130218776698481359758295040 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo))) = N3.frac (-43142494053230471264592088876847) (18275325546941746203399395737600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (36550651093883492406798791475200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (14277598083548239221405777920 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-44352316329831567804492590820021 : Int) * 36550651093883492406798791475200 - (41932671776387110226678581421899 : Int) * 36550651093883492406798791475200) * (14277598083548239221405777920 : Int) = (-33705073478991671105926239157 : Int) * 36550651093883492406798791475200 * 36550651093883492406798791475200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi))) = N3.frac (-33705073478991671105926239157) (14277598083548239221405777920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2178588574760168338227200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (557718675138603094586163200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-817443068768087574785814115419275306091 : Int) * 18275325546941746203399395737600 + (-43142494053230471264592088876847 : Int) * 2178588574760168338227200000000000000000) * (557718675138603094586163200000000000000000 : Int) = (-1525869858381439234592925032103456304531171 : Int) * 2178588574760168338227200000000000000000 * 18275325546941746203399395737600 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) = N3.frac (-1525869858381439234592925032103456304531171) (557718675138603094586163200000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (17428708598081346705817600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (14277598083548239221405777920 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (17428708598081346705817600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-6539544546739144789150379559190431630807 : Int) * 14277598083548239221405777920 + (-33705073478991671105926239157 : Int) * 17428708598081346705817600000000000000000) * (17428708598081346705817600000000000000000 : Int) = (-47683433070898899557126745717637697255807 : Int) * 17428708598081346705817600000000000000000 * 14277598083548239221405777920 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) = N3.frac (-47683433070898899557126745717637697255807) (17428708598081346705817600000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (557718675138603094586163200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (557718675138603094586163200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-1525869858381439234592925032103456304531171 : Int) * 1 + (0 : Int) * 557718675138603094586163200000000000000000) * (557718675138603094586163200000000000000000 : Int) = (-1525869858381439234592925032103456304531171 : Int) * 557718675138603094586163200000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) + (0 : Rat)) = N3.frac (-1525869858381439234592925032103456304531171) (557718675138603094586163200000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (17428708598081346705817600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (17428708598081346705817600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-47683433070898899557126745717637697255807 : Int) * 1 + (0 : Int) * 17428708598081346705817600000000000000000) * (17428708598081346705817600000000000000000 : Int) = (-47683433070898899557126745717637697255807 : Int) * 17428708598081346705817600000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) + (0 : Rat)) = N3.frac (-47683433070898899557126745717637697255807) (17428708598081346705817600000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (571103923341929568856231116800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (17428708598081346705817600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (4357177149520336676454400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-303493263873657698540527163847 : Int) * 17428708598081346705817600000000000000000 - (-47683433070898899557126745717637697255807 : Int) * 571103923341929568856231116800) * (4357177149520336676454400000000000000000 : Int) = (9605388420055827653102127379063049802233 : Int) * 571103923341929568856231116800 * 17428708598081346705817600000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) + (0 : Rat))) = N3.frac (9605388420055827653102127379063049802233) (4357177149520336676454400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (18275325546941746203399395737600 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (557718675138603094586163200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (69714834392325386823270400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-9711784442082804742369699149959 : Int) * 557718675138603094586163200000000000000000 - (-1525869858381439234592925032103456304531171 : Int) * 18275325546941746203399395737600) * (69714834392325386823270400000000000000000 : Int) = (153686214742127212893567155082729553935537 : Int) * 18275325546941746203399395737600 * 557718675138603094586163200000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) + (0 : Rat))) = N3.frac (153686214742127212893567155082729553935537) (69714834392325386823270400000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (6853247080103154826274773401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-11057674622788273301222635766194407128321 : Int) * (6853247080103154826274773401600000000000000 : Int) = (-11057674622788273301222635766194407128321 : Int) * 1 * 13706494160206309652549546803200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo)))))) = N3.frac (-11057674622788273301222635766194407128321) (6853247080103154826274773401600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (13706494160206309652549546803200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (6853247080103154826274773401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-11057674299232130578637337102608887030753 : Int) * (6853247080103154826274773401600000000000000 : Int) = (-11057674299232130578637337102608887030753 : Int) * 1 * 13706494160206309652549546803200000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi)))))) = N3.frac (-11057674299232130578637337102608887030753) (6853247080103154826274773401600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (4357177149520336676454400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (6853247080103154826274773401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (856655885012894353284346675200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((9605388420055827653102127379063049802233 : Int) * 6853247080103154826274773401600000000000000 - (-11057674299232130578637337102608887030753 : Int) * 4357177149520336676454400000000000000000) * (856655885012894353284346675200000000000000000 : Int) = (1889878415777740179543432726880654206396269789 : Int) * 4357177149520336676454400000000000000000 * 6853247080103154826274773401600000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))))))) = N3.frac (1889878415777740179543432726880654206396269789) (856655885012894353284346675200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (69714834392325386823270400000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (6853247080103154826274773401600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (856655885012894353284346675200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((153686214742127212893567155082729553935537 : Int) * 6853247080103154826274773401600000000000000 - (-11057674622788273301222635766194407128321 : Int) * 69714834392325386823270400000000000000000) * (856655885012894353284346675200000000000000000 : Int) = (1889878416079107726198806031127355059650918781 : Int) * 69714834392325386823270400000000000000000 * 6853247080103154826274773401600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))))))) = N3.frac (1889878416079107726198806031127355059650918781) (856655885012894353284346675200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (856655885012894353284346675200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (3426623540051577413137386700800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((1889878415777740179543432726880654206396269789 : Int) * 27412988320412619305099093606400000000000000 - (-11559144871509234064577712420587109802111387 : Int) * 856655885012894353284346675200000000000000000) * (3426623540051577413137386700800000000000000000 : Int) = (9004406772049614976245944960096005550849002531 : Int) * 856655885012894353284346675200000000000000000 * 27412988320412619305099093606400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)))))) = N3.frac (9004406772049614976245944960096005550849002531) (3426623540051577413137386700800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (856655885012894353284346675200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (27412988320412619305099093606400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (1142207846683859137712462233600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((1889878416079107726198806031127355059650918781 : Int) * 27412988320412619305099093606400000000000000 - (-11559144871979741249390992049362293154111387 : Int) * 856655885012894353284346675200000000000000000) * (1142207846683859137712462233600000000000000000 : Int) = (3001468924437966186989699376893235627622532833 : Int) * 856655885012894353284346675200000000000000000 * 27412988320412619305099093606400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)))))) = N3.frac (3001468924437966186989699376893235627622532833) (1142207846683859137712462233600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (18712230119 : Int) * (549755813888 : Int) = (18712230119 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G037082FS48.d.lo) = N3.frac (18712230119) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (9356115529 : Int) * (274877906944 : Int) = (9356115529 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G037082FS48.d.hi) = N3.frac (9356115529) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (3426623540051577413137386700800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (3426623540051577413137386700800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((9004406772049614976245944960096005550849002531 : Int) * 274877906944 - (9356115529 : Int) * 3426623540051577413137386700800000000000000000) * (3426623540051577413137386700800000000000000000 : Int) = (8887773587260249655430238915421005550849002531 : Int) * 3426623540051577413137386700800000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G037082FS48.d.hi)) = N3.frac (8887773587260249655430238915421005550849002531) (3426623540051577413137386700800000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (1142207846683859137712462233600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (1142207846683859137712462233600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((3001468924437966186989699376893235627622532833 : Int) * 549755813888 - (18712230119 : Int) * 1142207846683859137712462233600000000000000000) * (1142207846683859137712462233600000000000000000 : Int) = (2962591198125770880993676970405735627622532833 : Int) * 1142207846683859137712462233600000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G037082FS48.d.lo)) = N3.frac (2962591198125770880993676970405735627622532833) (1142207846683859137712462233600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G037082D.lo = N3.frac (8887773587260249655430238915421005550849002531) (3426623540051577413137386700800000000000000000) := by simp only [q11EdgeS005G037082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G037082D.hi = N3.frac (2962591198125770880993676970405735627622532833) (1142207846683859137712462233600000000000000000) := by simp only [q11EdgeS005G037082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (3426623540051577413137386700800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (3426623540051577413137386700800000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (8887773587260249655430238915421005550849002531 : Int) * 3426623540051577413137386700800000000000000000 = (8887773587260249655430238915421005550849002531 : Int) * 3426623540051577413137386700800000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.lo)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G037082FS48.d.hi)) = q11EdgeS005G037082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (1142207846683859137712462233600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (1142207846683859137712462233600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (2962591198125770880993676970405735627622532833 : Int) * 1142207846683859137712462233600000000000000000 = (2962591198125770880993676970405735627622532833 : Int) * 1142207846683859137712462233600000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E2.l.hi) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E2.a.hi)))) - (((q11EdgeS005G037082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * q11EdgeS005G037082E0.l.lo) + (q11EdgeS005G037082Yp * q11EdgeS005G037082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 0 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 5 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 6 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 7 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082PE.getD 8 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 0 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 1 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 2 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 4 dflt).l.hi) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G037082Xp * (q11EdgeS005G037082FE.getD 3 dflt).l.lo) + (q11EdgeS005G037082Yp * (q11EdgeS005G037082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G037082FS48.d.lo)) = q11EdgeS005G037082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G037082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S = q11EdgeS005G037082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S q11EdgeS005G037082X q11EdgeS005G037082Y q11EdgeS005G037082PE q11EdgeS005G037082FE q11EdgeS005G037082E0 q11EdgeS005G037082E2 q11LiteralS005G037082FS48 q11EdgeS005G037082W
    q11EdgeS005G037082X_exact q11EdgeS005G037082Y_exact q11EdgeS005G037082PE_exact q11EdgeS005G037082FE_exact q11EdgeS005G037082E0_exact q11EdgeS005G037082E2_exact q11LiteralS005G037082FS48_exact q11EdgeS005G037082WCore_exact
theorem q11EdgeS005G037082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S = (q11EdgeS005G037082W, q11EdgeS005G037082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G037082C q11LiteralS005G037082S q11EdgeS005G037082X q11EdgeS005G037082Y q11EdgeS005G037082Xp q11EdgeS005G037082Yp q11EdgeS005G037082PE q11EdgeS005G037082FE q11EdgeS005G037082E0 q11EdgeS005G037082E2 q11LiteralS005G037082FS48 q11EdgeS005G037082W q11EdgeS005G037082D
    q11EdgeS005G037082X_exact q11EdgeS005G037082Y_exact q11EdgeS005G037082Xp_exact q11EdgeS005G037082Yp_exact q11EdgeS005G037082PE_exact q11EdgeS005G037082FE_exact q11EdgeS005G037082E0_exact q11EdgeS005G037082E2_exact q11LiteralS005G037082FS48_exact q11EdgeS005G037082WCore_exact q11EdgeS005G037082DCore_exact
def q11EdgeS005G037082TAtanMagnitude : Rat := ((406925199 : Rat) / 25000000)
def q11EdgeS005G037082TAtanReduced : Rat := ((25000000 : Rat) / 406925199)
def q11EdgeS005G037082TAtanRatio : Rat := ((25000000 : Rat) / 406925199)
def q11EdgeS005G037082TAtanDown : Rat := ((67549984031 : Rat) / 1099511627776)
def q11EdgeS005G037082TAtanUp : Rat := ((2110937001 : Rat) / 34359738368)
def q11EdgeS005G037082TAtanIndex : Nat := 0
theorem q11EdgeS005G037082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G037082T = q11EdgeS005G037082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G037082T = N3.frac (406925199) (25000000) := by simp only [q11LiteralS005G037082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (25000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 25000000 ≤ (406925199 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G037082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G037082TAtanMagnitude = N3.frac (406925199) (25000000) := by simp only [q11EdgeS005G037082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (406925199 : Int) * 25000000 = (406925199 : Int) * 25000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G037082T = q11EdgeS005G037082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G037082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082TAtanMagnitude = q11EdgeS005G037082TAtanReduced := by
  have hBridge1 : q11EdgeS005G037082TAtanMagnitude = N3.frac (406925199) (25000000) := by simp only [q11EdgeS005G037082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G037082TAtanReduced = N3.frac (25000000) (406925199) := by simp only [q11EdgeS005G037082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (25000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 25000000 < (406925199 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G037082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 25000000 * (406925199 : Int) = (25000000 : Int) * 1 * (406925199 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G037082TAtanMagnitude) = N3.frac (25000000) (406925199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G037082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G037082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G037082TAtanMagnitude) = N3.frac (25000000) (406925199) := hBridge14.trans hBridge13
  have hInt16 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25000000 : Int) * 406925199 = (25000000 : Int) * 406925199 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G037082TAtanMagnitude) = q11EdgeS005G037082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G037082TAtanIndex_exact : atIdx q11EdgeS005G037082TAtanReduced = q11EdgeS005G037082TAtanIndex := by
  have hBridge1 : q11EdgeS005G037082TAtanReduced = N3.frac (25000000) (406925199) := by simp only [q11EdgeS005G037082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt26 : 0 < (406925199 : Int) := by decide +kernel
  have hInt27 : 0 < (8 : Int) := by decide +kernel
  have hInt28 : (25000000 : Int) * 8 < (1 : Int) * 406925199 := by decide +kernel
  have hBridge29 : q11EdgeS005G037082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS005G037082TAtanIndex]
theorem q11EdgeS005G037082TAtanRatio_exact : (q11EdgeS005G037082TAtanReduced - (q11EdgeS005G037082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082TAtanReduced * ((q11EdgeS005G037082TAtanIndex : Rat) / 4)) = q11EdgeS005G037082TAtanRatio := by
  have hBridge1 : q11EdgeS005G037082TAtanReduced = N3.frac (25000000) (406925199) := by simp only [q11EdgeS005G037082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G037082TAtanRatio = N3.frac (25000000) (406925199) := by simp only [q11EdgeS005G037082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS005G037082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G037082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((25000000 : Int) * 1 - (0 : Int) * 406925199) * (406925199 : Int) = (25000000 : Int) * 406925199 * 1 := by decide +kernel
  have hBridge18 : (q11EdgeS005G037082TAtanReduced - ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (25000000) (406925199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 406925199 * 1 := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082TAtanReduced * ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G037082TAtanReduced * ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (25000000 : Int) * 1 * (406925199 : Int) = (25000000 : Int) * 406925199 * (1 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G037082TAtanReduced - ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082TAtanReduced * ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (25000000) (406925199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (406925199 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (25000000 : Int) * 406925199 = (25000000 : Int) * 406925199 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082TAtanReduced - ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082TAtanReduced * ((q11EdgeS005G037082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082TAtanDown_exact : rdn q11EdgeS005G037082TAtanRatio = q11EdgeS005G037082TAtanDown := by
  have hBridge1 : q11EdgeS005G037082TAtanRatio = N3.frac (25000000) (406925199) := by simp only [q11EdgeS005G037082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (406925199 : Nat) := by decide +kernel
  have hInt3 : (67549984031 : Int) * 406925199 ≤ (25000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (25000000 : Int) * 1099511627776 < ((67549984031 : Int)+1) * 406925199 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G037082TAtanRatio * (1099511627776 : Rat)⌋ = (67549984031 : Int) := N3.floor_mul (67549984031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G037082TAtanRatio) = N3.frac (67549984031) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (67549984031 : Int) * 1099511627776 = (67549984031 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G037082TAtanRatio) = q11EdgeS005G037082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G037082TAtanUp_exact : rup q11EdgeS005G037082TAtanRatio = q11EdgeS005G037082TAtanUp := by
  have hBridge1 : q11EdgeS005G037082TAtanRatio = N3.frac (25000000) (406925199) := by simp only [q11EdgeS005G037082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G037082TAtanRatio) = N3.frac (-25000000) (406925199) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (25000000) (406925199))
  have hInt3 : 0 < (406925199 : Nat) := by decide +kernel
  have hInt4 : (-67549984032 : Int) * 406925199 ≤ (-25000000 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-25000000 : Int) * 1099511627776 < ((-67549984032 : Int)+1) * 406925199 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G037082TAtanRatio) * (1099511627776 : Rat)⌋ = (-67549984032 : Int) := N3.floor_mul (-67549984032 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G037082TAtanRatio) = N3.frac (67549984032) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082TAtanUp = N3.frac (2110937001) (34359738368) := by simp only [q11EdgeS005G037082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67549984032 : Int) * 34359738368 = (2110937001 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G037082TAtanRatio) = q11EdgeS005G037082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G037082TAtanH0 : Rat := ((8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G037082TAtanH1 : Rat := ((2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G037082TAtanH2 : Rat := ((1221133604730095273217585415886308361146132730619977997753827240563120709893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G037082TAtanH3 : Rat := ((144265216489465315492086907024910448747779213302975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G037082TAtanH4 : Rat := ((13257117012677625726687287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082TAtanP1 : Rat := ((4563000342588355008961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082TAtanP2 : Rat := ((20820972126461445178559073745893498390299521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082TAtanP3 : Rat := ((95006102946066164841620259372967388329346192887812495753429007681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082TAtanP4 : Rat := ((433512880290884434277124066268069289350794858785159631890550265127820125162632092829441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082TAtanP5 : Rat := ((1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082TAtanP6 : Rat := ((9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082TAtanH6_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 6 0 = q11EdgeS005G037082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G037082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G037082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G037082TAtanH5_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 5 1 = q11EdgeS005G037082TAtanH5 := by
  have hBridge1 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (-4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-4563000342588355008961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH6)) = q11EdgeS005G037082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 5 0 q11EdgeS005G037082TAtanH6 q11EdgeS005G037082TAtanH5
    q11EdgeS005G037082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f76383967caa8ed5 : q11EdgeS005G037082TAtanH4 = N3.frac (13257117012677625726687287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanH4_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 4 2 = q11EdgeS005G037082TAtanH4 := by
  have hBridge1 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (-4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-4563000342588355008961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4563000342588355008961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH5) = N3.frac (-4563000342588355008961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4563000342588355008961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257117012677625726687287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH5)) = N3.frac (13257117012677625726687287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082TAtanH4 = N3.frac (13257117012677625726687287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f76383967caa8ed5
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13257117012677625726687287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257117012677625726687287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH5)) = q11EdgeS005G037082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 4 1 q11EdgeS005G037082TAtanH5 q11EdgeS005G037082TAtanH4
    q11EdgeS005G037082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3629c2864f81155c : q11EdgeS005G037082TAtanH3 = N3.frac (144265216489465315492086907024910448747779213302975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanH3_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 3 3 = q11EdgeS005G037082TAtanH3 := by
  have hBridge1 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (-4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082TAtanH4 = N3.frac (13257117012677625726687287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f76383967caa8ed5
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-4563000342588355008961 : Int) * (13257117012677625726687287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60492229470581915725413059143081456879729778807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH4) = N3.frac (-60492229470581915725413059143081456879729778807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60492229470581915725413059143081456879729778807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144265216489465315492086907024910448747779213302975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH4)) = N3.frac (144265216489465315492086907024910448747779213302975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082TAtanH3 = N3.frac (144265216489465315492086907024910448747779213302975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3629c2864f81155c
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144265216489465315492086907024910448747779213302975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144265216489465315492086907024910448747779213302975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH4)) = q11EdgeS005G037082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 3 2 q11EdgeS005G037082TAtanH4 q11EdgeS005G037082TAtanH3
    q11EdgeS005G037082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_16f8d26b5efe6bb8 : q11EdgeS005G037082TAtanH2 = N3.frac (1221133604730095273217585415886308361146132730619977997753827240563120709893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanH2_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 2 4 = q11EdgeS005G037082TAtanH2 := by
  have hBridge1 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (-4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082TAtanH3 = N3.frac (144265216489465315492086907024910448747779213302975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3629c2864f81155c
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-4563000342588355008961 : Int) * (144265216489465315492086907024910448747779213302975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-658282232265013436727950425706834064462721982965188044889171386532958975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH3) = N3.frac (-658282232265013436727950425706834064462721982965188044889171386532958975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-658282232265013436727950425706834064462721982965188044889171386532958975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221133604730095273217585415886308361146132730619977997753827240563120709893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH3)) = N3.frac (1221133604730095273217585415886308361146132730619977997753827240563120709893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082TAtanH2 = N3.frac (1221133604730095273217585415886308361146132730619977997753827240563120709893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16f8d26b5efe6bb8
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1221133604730095273217585415886308361146132730619977997753827240563120709893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221133604730095273217585415886308361146132730619977997753827240563120709893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH3)) = q11EdgeS005G037082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 2 3 q11EdgeS005G037082TAtanH3 q11EdgeS005G037082TAtanH2
    q11EdgeS005G037082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_ea74592e947c7510 : q11EdgeS005G037082TAtanH1 = N3.frac (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanH1_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 1 5 = q11EdgeS005G037082TAtanH1 := by
  have hBridge1 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (-4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082TAtanH2 = N3.frac (1221133604730095273217585415886308361146132730619977997753827240563120709893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16f8d26b5efe6bb8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-4563000342588355008961 : Int) * (1221133604730095273217585415886308361146132730619977997753827240563120709893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5572033056729577622337979129563753495693835029375695622737601484452511935822602571361220696351173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH2) = N3.frac (-5572033056729577622337979129563753495693835029375695622737601484452511935822602571361220696351173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5572033056729577622337979129563753495693835029375695622737601484452511935822602571361220696351173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH2)) = N3.frac (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082TAtanH1 = N3.frac (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea74592e947c7510
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH2)) = q11EdgeS005G037082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 1 4 q11EdgeS005G037082TAtanH2 q11EdgeS005G037082TAtanH1
    q11EdgeS005G037082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f4a4ef5beef1dbd1 : q11EdgeS005G037082TAtanH0 = N3.frac (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanH0_exact : hsum (-q11EdgeS005G037082TAtanDown ^ 2) 0 6 = q11EdgeS005G037082TAtanH0 := by
  have hBridge1 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (-4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082TAtanH1 = N3.frac (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea74592e947c7510
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-4563000342588355008961 : Int) * (2461492993431921567543912091496268938870429888292558253666095455550211271340817232705159989715394107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11231793372308693598628123901531158025143032237393142845677606657805589932152529761128308343669367420925723961663631592827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH1) = N3.frac (-11231793372308693598628123901531158025143032237393142845677606657805589932152529761128308343669367420925723961663631592827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11231793372308693598628123901531158025143032237393142845677606657805589932152529761128308343669367420925723961663631592827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH1)) = N3.frac (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082TAtanH0 = N3.frac (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f4a4ef5beef1dbd1
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G037082TAtanDown ^ 2)) * q11EdgeS005G037082TAtanH1)) = q11EdgeS005G037082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G037082TAtanDown ^ 2) 0 5 q11EdgeS005G037082TAtanH1 q11EdgeS005G037082TAtanH0
    q11EdgeS005G037082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G037082TAtanP0_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G037082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_cc2bfcec8a80c296 : q11EdgeS005G037082TAtanP1 = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanP1_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082TAtanP1 := by
  have hBridge1 : q11EdgeS005G037082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge9 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (4563000342588355008961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G037082TAtanP0 * (q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G037082TAtanP1 = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc2bfcec8a80c296
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4563000342588355008961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4563000342588355008961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082TAtanP0 * (q11EdgeS005G037082TAtanDown ^ 2)) = q11EdgeS005G037082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082TAtanDown ^ 2) 0 q11EdgeS005G037082TAtanP0 q11EdgeS005G037082TAtanP1 q11EdgeS005G037082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_12a3c739de99cf04 : q11EdgeS005G037082TAtanP2 = N3.frac (20820972126461445178559073745893498390299521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanP2_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082TAtanP2 := by
  have hBridge1 : q11EdgeS005G037082TAtanP1 = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc2bfcec8a80c296
  have hBridge2 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge9 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4563000342588355008961 : Int) * (4563000342588355008961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20820972126461445178559073745893498390299521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G037082TAtanP1 * (q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (20820972126461445178559073745893498390299521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G037082TAtanP2 = N3.frac (20820972126461445178559073745893498390299521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12a3c739de99cf04
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20820972126461445178559073745893498390299521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20820972126461445178559073745893498390299521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082TAtanP1 * (q11EdgeS005G037082TAtanDown ^ 2)) = q11EdgeS005G037082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082TAtanDown ^ 2) 1 q11EdgeS005G037082TAtanP1 q11EdgeS005G037082TAtanP2 q11EdgeS005G037082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0be4407e481fa12 : q11EdgeS005G037082TAtanP3 = N3.frac (95006102946066164841620259372967388329346192887812495753429007681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanP3_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082TAtanP3 := by
  have hBridge1 : q11EdgeS005G037082TAtanP2 = N3.frac (20820972126461445178559073745893498390299521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12a3c739de99cf04
  have hBridge2 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge9 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (20820972126461445178559073745893498390299521 : Int) * (4563000342588355008961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (95006102946066164841620259372967388329346192887812495753429007681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G037082TAtanP2 * (q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (95006102946066164841620259372967388329346192887812495753429007681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G037082TAtanP3 = N3.frac (95006102946066164841620259372967388329346192887812495753429007681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a0be4407e481fa12
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95006102946066164841620259372967388329346192887812495753429007681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (95006102946066164841620259372967388329346192887812495753429007681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082TAtanP2 * (q11EdgeS005G037082TAtanDown ^ 2)) = q11EdgeS005G037082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082TAtanDown ^ 2) 2 q11EdgeS005G037082TAtanP2 q11EdgeS005G037082TAtanP3 q11EdgeS005G037082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_2cdd41c1e4b92471 : q11EdgeS005G037082TAtanP4 = N3.frac (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanP4_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082TAtanP4 := by
  have hBridge1 : q11EdgeS005G037082TAtanP3 = N3.frac (95006102946066164841620259372967388329346192887812495753429007681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a0be4407e481fa12
  have hBridge2 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge9 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (95006102946066164841620259372967388329346192887812495753429007681 : Int) * (4563000342588355008961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G037082TAtanP3 * (q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G037082TAtanP4 = N3.frac (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cdd41c1e4b92471
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082TAtanP3 * (q11EdgeS005G037082TAtanDown ^ 2)) = q11EdgeS005G037082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082TAtanDown ^ 2) 3 q11EdgeS005G037082TAtanP3 q11EdgeS005G037082TAtanP4 q11EdgeS005G037082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_8fc6ef231ae704fb : q11EdgeS005G037082TAtanP5 = N3.frac (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanP5_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082TAtanP5 := by
  have hBridge1 : q11EdgeS005G037082TAtanP4 = N3.frac (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cdd41c1e4b92471
  have hBridge2 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge9 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (433512880290884434277124066268069289350794858785159631890550265127820125162632092829441 : Int) * (4563000342588355008961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G037082TAtanP4 * (q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G037082TAtanP5 = N3.frac (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fc6ef231ae704fb
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082TAtanP4 * (q11EdgeS005G037082TAtanDown ^ 2)) = q11EdgeS005G037082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082TAtanDown ^ 2) 4 q11EdgeS005G037082TAtanP4 q11EdgeS005G037082TAtanP5 q11EdgeS005G037082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e348da93584154e : q11EdgeS005G037082TAtanP6 = N3.frac (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanP6_exact : (q11EdgeS005G037082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082TAtanP6 := by
  have hBridge1 : q11EdgeS005G037082TAtanP5 = N3.frac (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fc6ef231ae704fb
  have hBridge2 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (67549984031 : Int) * (67549984031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4563000342588355008961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G037082TAtanDown ^ 2) = (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanDown) := pow_two q11EdgeS005G037082TAtanDown
  have hBridge9 : (q11EdgeS005G037082TAtanDown ^ 2) = N3.frac (4563000342588355008961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1978119421283770207657245868773363576553832563172680915854190291141214067442072580751371577227833943399620801 : Int) * (4563000342588355008961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G037082TAtanP5 * (q11EdgeS005G037082TAtanDown ^ 2)) = N3.frac (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G037082TAtanP6 = N3.frac (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e348da93584154e
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082TAtanP5 * (q11EdgeS005G037082TAtanDown ^ 2)) = q11EdgeS005G037082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082TAtanDown ^ 2) 5 q11EdgeS005G037082TAtanP5 q11EdgeS005G037082TAtanP6 q11EdgeS005G037082TAtanP5_exact hBridge19
def q11EdgeS005G037082TAtanSeries : QI := ⟨((9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Rat) / (45045 * 2 ^ 520)), ((9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G037082TAtanShifted : QI := ⟨((9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Rat) / (45045 * 2 ^ 520)), ((9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G037082TAtanPositive : QI := ⟨((4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G037082TAtanValue : QI := ⟨((1659643637655 : Rat) / 1099511627776), ((1659643637657 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_97c6faba8d8a9f65 : q11EdgeS005G037082TAtanSeries.lo = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_4fa1dd59ff9e9cb6 : q11EdgeS005G037082TAtanSeries.hi = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G037082TAtanSeries_exact : atser q11EdgeS005G037082TAtanRatio = q11EdgeS005G037082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G037082TAtanRatio q11EdgeS005G037082TAtanDown q11EdgeS005G037082TAtanUp q11EdgeS005G037082TAtanH0 q11EdgeS005G037082TAtanP6 q11EdgeS005G037082TAtanSeries
    q11EdgeS005G037082TAtanDown_exact q11EdgeS005G037082TAtanUp_exact q11EdgeS005G037082TAtanH0_exact q11EdgeS005G037082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G037082TAtanSeries.lo = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97c6faba8d8a9f65
      have hBridge3 : q11EdgeS005G037082TAtanSeries.hi = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fa1dd59ff9e9cb6
      have hBridge4 : q11EdgeS005G037082TAtanDown = N3.frac (67549984031) (1099511627776) := by simp only [q11EdgeS005G037082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G037082TAtanUp = N3.frac (2110937001) (34359738368) := by simp only [q11EdgeS005G037082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G037082TAtanH0 = N3.frac (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f4a4ef5beef1dbd1
      have hBridge7 : q11EdgeS005G037082TAtanP6 = N3.frac (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e348da93584154e
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (67549984031 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (67549984031 : Int) * (8936264034198829569559131807088904986527287539915866329112557063755538420356202209630592840772008218504478766923906432955013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (603644492806930575302609957279079704437194543467062045615083820058262869182868424592353460803212080871778299407688450538249300291397403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanH0) = N3.frac (603644492806930575302609957279079704437194543467062045615083820058262869182868424592353460803212080871778299407688450538249300291397403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (67549984031 : Int) * (9026159596998522006424764672640988844244213724329120791303899799448225175747176452723630995456071316084601300940817805176356997761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) = N3.frac (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((603644492806930575302609957279079704437194543467062045615083820058262869182868424592353460803212080871778299407688450538249300291397403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanH0) - ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((603644492806930575302609957279079704437194543467062045615083820058262869182868424592353460803212080871778299407688450538249300291397403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (609716936638507557064594933039831739024745783342583145640848515120751713233013937874820500199394250963511971323554068015743384337510652754591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9486898371892185836367296499402043523520271661148023084349937196976281380551441037373448876657883281482790180213098339569457978027696434731269149399180462649879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanH0) + ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (9486898371892185836367296499402043523520271661148023084349937196976281380551441037373448876657883281482790180213098339569457978027696434731269149399180462649879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((2110937001 : Int) * 1099511627776 - (67549984031 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G037082TAtanUp - q11EdgeS005G037082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((9486898371892185836367296499402043523520271661148023084349937196976281380551441037373448876657883281482790180213098339569457978027696434731269149399180462649879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanH0) + ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G037082TAtanUp - q11EdgeS005G037082TAtanDown)) = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanH0) - ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G037082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanH0) + ((q11EdgeS005G037082TAtanDown * q11EdgeS005G037082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G037082TAtanUp - q11EdgeS005G037082TAtanDown)) = q11EdgeS005G037082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_75f44e72ddbda3ff : q11EdgeS005G037082TAtanShifted.lo = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_969ac0b15743e517 : q11EdgeS005G037082TAtanShifted.hi = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G037082TAtanShifted_exact : atanS q11EdgeS005G037082TAtanReduced = q11EdgeS005G037082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G037082TAtanReduced q11EdgeS005G037082TAtanRatio q11EdgeS005G037082TAtanIndex q11EdgeS005G037082TAtanSeries q11EdgeS005G037082TAtanShifted
    q11EdgeS005G037082TAtanIndex_exact q11EdgeS005G037082TAtanRatio_exact q11EdgeS005G037082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G037082TAtanShifted.lo = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75f44e72ddbda3ff
      have hBridge3 : q11EdgeS005G037082TAtanShifted.hi = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969ac0b15743e517
      have hBridge4 : q11EdgeS005G037082TAtanSeries.lo = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97c6faba8d8a9f65
      have hBridge5 : q11EdgeS005G037082TAtanSeries.hi = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fa1dd59ff9e9cb6
      have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS005G037082TAtanSeries.lo) = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS005G037082TAtanSeries.hi) = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt18 : (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS005G037082TAtanSeries.lo) = q11EdgeS005G037082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt21 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt22 : (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS005G037082TAtanSeries.hi) = q11EdgeS005G037082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS005G037082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_18487c5f3cfe0bc4 : q11EdgeS005G037082TAtanPositive.lo = N3.frac (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f094ccde8f60d52 : q11EdgeS005G037082TAtanPositive.hi = N3.frac (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082TAtanPositive_exact : atanP q11EdgeS005G037082TAtanMagnitude = q11EdgeS005G037082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082TAtanMagnitude q11EdgeS005G037082TAtanReduced q11EdgeS005G037082TAtanShifted q11EdgeS005G037082TAtanPositive q11EdgeS005G037082TAtanReduced_exact q11EdgeS005G037082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G037082TAtanMagnitude = N3.frac (406925199) (25000000) := by simp only [q11EdgeS005G037082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082TAtanShifted.lo = N3.frac (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75f44e72ddbda3ff
  have hBridge3 : q11EdgeS005G037082TAtanShifted.hi = N3.frac (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969ac0b15743e517
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 25000000 < (406925199 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9486898372032804999816280369464627570736304837390468687686280822466732105797765907348585219016202469895285176053992743681821739356021888795742690210802303627799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082TAtanShifted.hi) = N3.frac (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9486898371892181611028925594544673065877385695114071642861658632875082089471231250564076171871293808976723798410939162431496705798005085629615690450356873334249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082TAtanShifted.lo) = N3.frac (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082TAtanPositive.lo = N3.frac (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18487c5f3cfe0bc4
  have hBridge46 : q11EdgeS005G037082TAtanPositive.hi = N3.frac (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f094ccde8f60d52
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082TAtanShifted.hi) = q11EdgeS005G037082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082TAtanShifted.lo) = q11EdgeS005G037082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082TAtanValue_exact : atanI q11LiteralS005G037082T = q11EdgeS005G037082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G037082T q11EdgeS005G037082TAtanMagnitude q11EdgeS005G037082TAtanPositive q11EdgeS005G037082TAtanValue q11EdgeS005G037082TAtanMagnitude_exact q11EdgeS005G037082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G037082T = N3.frac (406925199) (25000000) := by simp only [q11LiteralS005G037082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082TAtanPositive.lo = N3.frac (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18487c5f3cfe0bc4
  have hBridge3 : q11EdgeS005G037082TAtanPositive.hi = N3.frac (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f094ccde8f60d52
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 ≤ (406925199 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G037082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt10 : (1659643637655 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2401850664529103821402049238949832971440996166580022257550660876335163005601031119424166779180899770444464427282716125310145849554664098545539166955675203520112748749737951232 rfl
  have hInt11 : (4451326369296820359966603758809304293689652721130835905760786277528074835679359651441738713896510473724930786493706804648612658671245928343586917073281843816264904631243655557 : Int) * 1099511627776 < ((1659643637655 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 547146934124530389292833358922151104790976652700174811294836317182643931579940187070171246995507284732769386447802742662057976867524052056204503549593634879887251250262048767 rfl
  have hBridge12 : (rdn q11EdgeS005G037082TAtanPositive.lo) = N3.frac (1659643637655) 1099511627776 := root129_rdn_cert (1659643637655 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt14 : ((1659643637657 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2401939292509541770052353423912825432138533727403126465683030612251486935333544891017997323113016034180062746640468698659518468732964953517551305119507146425878453218101428223 rfl
  have hInt15 : (4451326369299502538264798964524892153632800732262369536866292725746020659286651229221166071167424116667134558565107287442853721110679788002626078748431065634137781614141093499 : Int) * 1099511627776 ≤ (1659643637657 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 547058306144092440642529173959158644093439091877070603162466581266320001847426415476340703063391020997171067090050169312685357689223197084192365385761691974121546781898571776 rfl
  have hBridge16 : (rup q11EdgeS005G037082TAtanPositive.hi) = N3.frac (1659643637657) 1099511627776 := root129_rup_cert (1659643637657 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G037082TAtanValue.lo = N3.frac (1659643637655) (1099511627776) := by simp only [q11EdgeS005G037082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G037082TAtanValue.hi = N3.frac (1659643637657) (1099511627776) := by simp only [q11EdgeS005G037082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1659643637655 : Int) * 1099511627776 = (1659643637655 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G037082TAtanPositive.lo) = q11EdgeS005G037082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1659643637657 : Int) * 1099511627776 = (1659643637657 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G037082TAtanPositive.hi) = q11EdgeS005G037082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G037082T : QI := ⟨((1659643637655 : Rat) / 549755813888), ((1659643637657 : Rat) / 549755813888)⟩
theorem q11EdgeS005G037082T_exact : smul 2 (atanI q11LiteralS005G037082T) = q11EdgeS005G037082T := by
  exact q11TFromAtan082_exact q11LiteralS005G037082T q11EdgeS005G037082TAtanValue q11EdgeS005G037082T q11EdgeS005G037082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G037082TAtanValue.lo = N3.frac (1659643637655) (1099511627776) := by simp only [q11EdgeS005G037082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G037082TAtanValue.hi = N3.frac (1659643637657) (1099511627776) := by simp only [q11EdgeS005G037082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G037082T.lo = N3.frac (1659643637655) (549755813888) := by simp only [q11EdgeS005G037082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G037082T.hi = N3.frac (1659643637657) (549755813888) := by simp only [q11EdgeS005G037082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1659643637655 : Int) * (549755813888 : Int) = (1659643637655 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G037082TAtanValue.lo) = N3.frac (1659643637655) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1659643637655 : Int) * 549755813888 = (1659643637655 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G037082TAtanValue.lo) = q11EdgeS005G037082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1659643637657 : Int) * (549755813888 : Int) = (1659643637657 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G037082TAtanValue.hi) = N3.frac (1659643637657) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1659643637657 : Int) * 549755813888 = (1659643637657 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G037082TAtanValue.hi) = q11EdgeS005G037082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
