/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.LiteralCoordinates
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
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

def q11LiteralS005G035082FS00 : FS := ⟨((1 : Rat) / 1), ((-50194838657288481 : Rat) / 51444838657288481), ((0 : Rat) / 1), ((11271627950000000 : Rat) / 51444838657288481), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G035082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 0 = q11LiteralS005G035082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S q11LiteralS005G035082FS00 ?_
  have hBridge1 : q11LiteralS005G035082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS00.c1 = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS00.s1 = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G035082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-50194838657288481 : Int) * 51444838657288481 = (-50194838657288481 : Int) * 51444838657288481 := by decide +kernel
  have hBridge21 : q11LiteralS005G035082C = q11LiteralS005G035082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G035082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (11271627950000000 : Int) * 51444838657288481 = (11271627950000000 : Int) * 51444838657288481 := by decide +kernel
  have hBridge29 : q11LiteralS005G035082S = q11LiteralS005G035082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G035082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G035082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G035082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G035082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G035082FS01 : FS := ⟨((-50194838657288481 : Rat) / 51444838657288481), ((2392472231188000875650303255287361 : Rat) / 2646571424474443280650303255287361), ((11271627950000000 : Rat) / 51444838657288481), ((-1131555092710466627305287900000000 : Rat) / 2646571424474443280650303255287361), ⟨((-57425460769 : Rat) / 137438953472), ((-459403686149 : Rat) / 1099511627776)⟩, ⟨((103162547537 : Rat) / 1099511627776), ((103162547539 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G035082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 1 = q11LiteralS005G035082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 0 q11LiteralS005G035082FS00 q11LiteralS005G035082FS01
    q11LiteralS005G035082FS00_exact ?_
  have hBridge1 : q11LiteralS005G035082FS01.c0 = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS01.c1 = N3.frac (2392472231188000875650303255287361) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS01.s0 = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS01.s1 = N3.frac (-1131555092710466627305287900000000) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS01.v.lo = N3.frac (-57425460769) (137438953472) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS01.v.hi = N3.frac (-459403686149) (1099511627776) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS01.d.lo = N3.frac (103162547537) (1099511627776) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS01.d.hi = N3.frac (103162547539) (1099511627776) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS00.c1 = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS00.s1 = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G035082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (-50194838657288481 : Int) * (2646571424474443280650303255287361 : Int) = (5039043655662444156300606510574722 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS00.c1) = N3.frac (5039043655662444156300606510574722) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((5039043655662444156300606510574722 : Int) * 1 - (1 : Int) * 2646571424474443280650303255287361) * (2646571424474443280650303255287361 : Int) = (2392472231188000875650303255287361 : Int) * 2646571424474443280650303255287361 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS00.c1) - q11LiteralS005G035082FS00.c0) = N3.frac (2392472231188000875650303255287361) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (11271627950000000 : Int) * (2646571424474443280650303255287361 : Int) = (-1131555092710466627305287900000000 : Int) * 51444838657288481 * 51444838657288481 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS00.s1) = N3.frac (-1131555092710466627305287900000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1131555092710466627305287900000000 : Int) * 1 - (0 : Int) * 2646571424474443280650303255287361) * (2646571424474443280650303255287361 : Int) = (-1131555092710466627305287900000000 : Int) * 2646571424474443280650303255287361 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS00.s1) - q11LiteralS005G035082FS00.s0) = N3.frac (-1131555092710466627305287900000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (11271627950000000 : Int) * (51444838657288481 : Int) = (11271627950000000 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) = N3.frac (11271627950000000) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-50194838657288481 : Int) * 1 < (0 : Int) * 51444838657288481 := by decide +kernel
  have hBridge70 : q11LiteralS005G035082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (56564198292748947950724448256 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-50194838657288481 : Int) * (470844197229 : Int) * (56564198292748947950724448256 : Int) = (-23633948512630171086313819149 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-23633948512630171086313819149) (56564198292748947950724448256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (56564198292748947950724448256 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (56564198292748947950724448256 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 56564198292748947950724448256 + (-23633948512630171086313819149 : Int) * 1) * (56564198292748947950724448256 : Int) = (-23633948512630171086313819149 : Int) * 1 * 56564198292748947950724448256 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS00.v.lo + (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-23633948512630171086313819149) (56564198292748947950724448256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (56564198292748947950724448256 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-50194838657288481 : Int) * (470844197227 : Int) * (56564198292748947950724448256 : Int) = (-23633948512529781408999242187 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-23633948512529781408999242187) (56564198292748947950724448256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (56564198292748947950724448256 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (56564198292748947950724448256 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 56564198292748947950724448256 + (-23633948512529781408999242187 : Int) * 1) * (56564198292748947950724448256 : Int) = (-23633948512529781408999242187 : Int) * 1 * 56564198292748947950724448256 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS00.v.hi + (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-23633948512529781408999242187) (56564198292748947950724448256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 51444838657288481 ≤ (11271627950000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (11271627950000000 : Int) * (470844197227 : Int) * (441907799162101155865034752 : Int) = (41462348543430981989453125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (41462348543430981989453125) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 441907799162101155865034752 + (41462348543430981989453125 : Int) * 1) * (441907799162101155865034752 : Int) = (41462348543430981989453125 : Int) * 1 * 441907799162101155865034752 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (41462348543430981989453125) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (11271627950000000 : Int) * (470844197229 : Int) * (441907799162101155865034752 : Int) = (41462348543607101176171875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (41462348543607101176171875) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (441907799162101155865034752 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 441907799162101155865034752 + (41462348543607101176171875 : Int) * 1) * (441907799162101155865034752 : Int) = (41462348543607101176171875 : Int) * 1 * 441907799162101155865034752 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (41462348543607101176171875) (441907799162101155865034752) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (56564198292748947950724448256 : Nat) := by decide +kernel
  have hInt116 : (-459403686152 : Int) * 56564198292748947950724448256 ≤ (-23633948512630171086313819149 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-23633948512630171086313819149 : Int) * 1099511627776 < ((-459403686152 : Int) + 1) * 56564198292748947950724448256 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS00.v.lo + (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-459403686152) 1099511627776 := root129_rdn_cert (-459403686152 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (56564198292748947950724448256 : Nat) := by decide +kernel
  have hInt120 : ((-459403686149 : Int) - 1) * 56564198292748947950724448256 < (-23633948512529781408999242187 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-23633948512529781408999242187 : Int) * 1099511627776 ≤ (-459403686149 : Int) * 56564198292748947950724448256 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS00.v.hi + (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-459403686149) 1099511627776 := root129_rup_cert (-459403686149 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (441907799162101155865034752 : Nat) := by decide +kernel
  have hInt124 : (103162547537 : Int) * 441907799162101155865034752 ≤ (41462348543430981989453125 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (41462348543430981989453125 : Int) * 1099511627776 < ((103162547537 : Int) + 1) * 441907799162101155865034752 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (103162547537) 1099511627776 := root129_rdn_cert (103162547537 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (441907799162101155865034752 : Nat) := by decide +kernel
  have hInt128 : ((103162547539 : Int) - 1) * 441907799162101155865034752 < (41462348543607101176171875 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (41462348543607101176171875 : Int) * 1099511627776 ≤ (103162547539 : Int) * 441907799162101155865034752 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (103162547539) 1099511627776 := root129_rup_cert (103162547539 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-50194838657288481 : Int) * 51444838657288481 = (-50194838657288481 : Int) * 51444838657288481 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS00.c1 = q11LiteralS005G035082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (2392472231188000875650303255287361 : Int) * 2646571424474443280650303255287361 = (2392472231188000875650303255287361 : Int) * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS00.c1) - q11LiteralS005G035082FS00.c0) = q11LiteralS005G035082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (11271627950000000 : Int) * 51444838657288481 = (11271627950000000 : Int) * 51444838657288481 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS00.s1 = q11LiteralS005G035082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-1131555092710466627305287900000000 : Int) * 2646571424474443280650303255287361 = (-1131555092710466627305287900000000 : Int) * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS00.s1) - q11LiteralS005G035082FS00.s0) = q11LiteralS005G035082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-459403686152 : Int) * 137438953472 = (-57425460769 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS00.v.lo + (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G035082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-459403686149 : Int) * 1099511627776 = (-459403686149 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS00.v.hi + (q11LiteralS005G035082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G035082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (103162547537 : Int) * 1099511627776 = (103162547537 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G035082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (103162547539 : Int) * 1099511627776 = (103162547539 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G035082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G035082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G035082FS02 : FS := ⟨((2392472231188000875650303255287361 : Rat) / 2646571424474443280650303255287361), ((-107335289626564553275490521256442637699702730188641 : Rat) / 136152439927077881164056432878425448949702730188641), ((-1131555092710466627305287900000000 : Rat) / 2646571424474443280650303255287361), ((83765282181092513692076517544819010588019850000000 : Rat) / 136152439927077881164056432878425448949702730188641), ⟨((-308144999727 : Rat) / 1099511627776), ((-154072499861 : Rat) / 549755813888)⟩, ⟨((-19958756963 : Rat) / 549755813888), ((-19958756961 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G035082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 2 = q11LiteralS005G035082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 1 q11LiteralS005G035082FS01 q11LiteralS005G035082FS02
    q11LiteralS005G035082FS01_exact ?_
  have hBridge1 : q11LiteralS005G035082FS02.c0 = N3.frac (2392472231188000875650303255287361) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS02.c1 = N3.frac (-107335289626564553275490521256442637699702730188641) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS02.s0 = N3.frac (-1131555092710466627305287900000000) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS02.s1 = N3.frac (83765282181092513692076517544819010588019850000000) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS02.v.lo = N3.frac (-308144999727) (1099511627776) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS02.v.hi = N3.frac (-154072499861) (549755813888) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS02.d.lo = N3.frac (-19958756963) (549755813888) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS02.d.hi = N3.frac (-19958756961) (549755813888) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS01.c0 = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS01.c1 = N3.frac (2392472231188000875650303255287361) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS01.s0 = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS01.s1 = N3.frac (-1131555092710466627305287900000000) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS01.v.lo = N3.frac (-57425460769) (137438953472) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS01.v.hi = N3.frac (-459403686149) (1099511627776) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS01.d.lo = N3.frac (103162547537) (1099511627776) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS01.d.hi = N3.frac (103162547539) (1099511627776) := by simp only [q11LiteralS005G035082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (2392472231188000875650303255287361 : Int) * (136152439927077881164056432878425448949702730188641 : Int) = (-240179515273049380338734075065758885399405460377282 : Int) * 51444838657288481 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS01.c1) = N3.frac (-240179515273049380338734075065758885399405460377282) (136152439927077881164056432878425448949702730188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-240179515273049380338734075065758885399405460377282 : Int) * 51444838657288481 - (-50194838657288481 : Int) * 136152439927077881164056432878425448949702730188641) * (136152439927077881164056432878425448949702730188641 : Int) = (-107335289626564553275490521256442637699702730188641 : Int) * 136152439927077881164056432878425448949702730188641 * 51444838657288481 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS01.c1) - q11LiteralS005G035082FS01.c0) = N3.frac (-107335289626564553275490521256442637699702730188641) (136152439927077881164056432878425448949702730188641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (-1131555092710466627305287900000000 : Int) * (136152439927077881164056432878425448949702730188641 : Int) = (113596450620869962634944169893092014117359800000000 : Int) * 51444838657288481 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS01.s1) = N3.frac (113596450620869962634944169893092014117359800000000) (136152439927077881164056432878425448949702730188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((113596450620869962634944169893092014117359800000000 : Int) * 51444838657288481 - (11271627950000000 : Int) * 136152439927077881164056432878425448949702730188641) * (136152439927077881164056432878425448949702730188641 : Int) = (83765282181092513692076517544819010588019850000000 : Int) * 136152439927077881164056432878425448949702730188641 * 51444838657288481 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS01.s1) - q11LiteralS005G035082FS01.s0) = N3.frac (83765282181092513692076517544819010588019850000000) (136152439927077881164056432878425448949702730188641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-1131555092710466627305287900000000 : Int) * (2646571424474443280650303255287361 : Int) = (-2263110185420933254610575800000000 : Int) * 1 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) = N3.frac (-2263110185420933254610575800000000) (2646571424474443280650303255287361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (2646571424474443280650303255287361 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 2646571424474443280650303255287361 ≤ (2392472231188000875650303255287361 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G035082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (363742006868667772102400067006129746468667392 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2392472231188000875650303255287361 : Int) * (20915442193 : Int) * (363742006868667772102400067006129746468667392 : Int) = (50039614649770364029897299018882520599022673 : Int) * 2646571424474443280650303255287361 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (50039614649770364029897299018882520599022673) (363742006868667772102400067006129746468667392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (363742006868667772102400067006129746468667392 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (22733875429291735756400004187883109154291712 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-57425460769 : Int) * 363742006868667772102400067006129746468667392 + (50039614649770364029897299018882520599022673 : Int) * 137438953472) * (22733875429291735756400004187883109154291712 : Int) = (-6371310553671451564137646710973426270501121 : Int) * 137438953472 * 363742006868667772102400067006129746468667392 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS01.v.lo + (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-6371310553671451564137646710973426270501121) (22733875429291735756400004187883109154291712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (2909936054949342176819200536049037971749339136 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (2392472231188000875650303255287361 : Int) * (167323537545 : Int) * (2909936054949342176819200536049037971749339136 : Int) = (400316917200555384470366393026710468047468745 : Int) * 2646571424474443280650303255287361 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (400316917200555384470366393026710468047468745) (2909936054949342176819200536049037971749339136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (2909936054949342176819200536049037971749339136 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (727484013737335544204800134012259492937334784 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-459403686149 : Int) * 2909936054949342176819200536049037971749339136 + (400316917200555384470366393026710468047468745 : Int) * 1099511627776) * (727484013737335544204800134012259492937334784 : Int) = (-203881937714903403426251862071749337400748511 : Int) * 1099511627776 * 2909936054949342176819200536049037971749339136 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS01.v.hi + (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-203881937714903403426251862071749337400748511) (727484013737335544204800134012259492937334784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (2646571424474443280650303255287361 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-2263110185420933254610575800000000 : Int) * 1 < (0 : Int) * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (5683468857322933939100001046970777288572928 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-2263110185420933254610575800000000 : Int) * (167323537545 : Int) * (5683468857322933939100001046970777288572928 : Int) = (-739592972810061400501507273877672677734375 : Int) * 2646571424474443280650303255287361 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-739592972810061400501507273877672677734375) (5683468857322933939100001046970777288572928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (5683468857322933939100001046970777288572928 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (2909936054949342176819200536049037971749339136 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((103162547537 : Int) * 5683468857322933939100001046970777288572928 + (-739592972810061400501507273877672677734375 : Int) * 1099511627776) * (2909936054949342176819200536049037971749339136 : Int) = (-105644551691340876875074582378320185242220143 : Int) * 1099511627776 * 5683468857322933939100001046970777288572928 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-105644551691340876875074582378320185242220143) (2909936054949342176819200536049037971749339136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (710433607165366742387500130871347161071616 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-2263110185420933254610575800000000 : Int) * (20915442193 : Int) * (710433607165366742387500130871347161071616 : Int) = (-92449121600705157927575876701845174609375 : Int) * 2646571424474443280650303255287361 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-92449121600705157927575876701845174609375) (710433607165366742387500130871347161071616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (710433607165366742387500130871347161071616 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (2909936054949342176819200536049037971749339136 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((103162547539 : Int) * 710433607165366742387500130871347161071616 + (-92449121600705157927575876701845174609375 : Int) * 1099511627776) * (2909936054949342176819200536049037971749339136 : Int) = (-105644551683784623840704762562409002931645421 : Int) * 1099511627776 * 710433607165366742387500130871347161071616 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-105644551683784623840704762562409002931645421) (2909936054949342176819200536049037971749339136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (22733875429291735756400004187883109154291712 : Nat) := by decide +kernel
  have hInt116 : (-308144999727 : Int) * 22733875429291735756400004187883109154291712 ≤ (-6371310553671451564137646710973426270501121 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-6371310553671451564137646710973426270501121 : Int) * 1099511627776 < ((-308144999727 : Int) + 1) * 22733875429291735756400004187883109154291712 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS01.v.lo + (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-308144999727) 1099511627776 := root129_rdn_cert (-308144999727 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (727484013737335544204800134012259492937334784 : Nat) := by decide +kernel
  have hInt120 : ((-308144999722 : Int) - 1) * 727484013737335544204800134012259492937334784 < (-203881937714903403426251862071749337400748511 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-203881937714903403426251862071749337400748511 : Int) * 1099511627776 ≤ (-308144999722 : Int) * 727484013737335544204800134012259492937334784 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS01.v.hi + (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-308144999722) 1099511627776 := root129_rup_cert (-308144999722 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (2909936054949342176819200536049037971749339136 : Nat) := by decide +kernel
  have hInt124 : (-39917513926 : Int) * 2909936054949342176819200536049037971749339136 ≤ (-105644551691340876875074582378320185242220143 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-105644551691340876875074582378320185242220143 : Int) * 1099511627776 < ((-39917513926 : Int) + 1) * 2909936054949342176819200536049037971749339136 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-39917513926) 1099511627776 := root129_rdn_cert (-39917513926 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (2909936054949342176819200536049037971749339136 : Nat) := by decide +kernel
  have hInt128 : ((-39917513922 : Int) - 1) * 2909936054949342176819200536049037971749339136 < (-105644551683784623840704762562409002931645421 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-105644551683784623840704762562409002931645421 : Int) * 1099511627776 ≤ (-39917513922 : Int) * 2909936054949342176819200536049037971749339136 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-39917513922) 1099511627776 := root129_rup_cert (-39917513922 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (2392472231188000875650303255287361 : Int) * 2646571424474443280650303255287361 = (2392472231188000875650303255287361 : Int) * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS01.c1 = q11LiteralS005G035082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-107335289626564553275490521256442637699702730188641 : Int) * 136152439927077881164056432878425448949702730188641 = (-107335289626564553275490521256442637699702730188641 : Int) * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS01.c1) - q11LiteralS005G035082FS01.c0) = q11LiteralS005G035082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-1131555092710466627305287900000000 : Int) * 2646571424474443280650303255287361 = (-1131555092710466627305287900000000 : Int) * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS01.s1 = q11LiteralS005G035082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (83765282181092513692076517544819010588019850000000 : Int) * 136152439927077881164056432878425448949702730188641 = (83765282181092513692076517544819010588019850000000 : Int) * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS01.s1) - q11LiteralS005G035082FS01.s0) = q11LiteralS005G035082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-308144999727 : Int) * 1099511627776 = (-308144999727 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS01.v.lo + (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G035082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-308144999722 : Int) * 549755813888 = (-154072499861 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS01.v.hi + (q11LiteralS005G035082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G035082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-39917513926 : Int) * 549755813888 = (-19958756963 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G035082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-39917513922 : Int) * 549755813888 = (-19958756961 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G035082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G035082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G035082FS03 : FS := ⟨((-107335289626564553275490521256442637699702730188641 : Rat) / 136152439927077881164056432878425448949702730188641), ((4443506449166698385677921187196586564739393510832678612402686344321 : Rat) / 7004340304844683833980905891309635481233448114605498612402686344321), ((83765282181092513692076517544819010588019850000000 : Rat) / 136152439927077881164056432878425448949702730188641), ((-5414428274738310554312510936257211881257571001142378672463800000000 : Rat) / 7004340304844683833980905891309635481233448114605498612402686344321), ⟨((-89757440467 : Rat) / 274877906944), ((-359029761861 : Rat) / 1099511627776)⟩, ⟨((39607530241 : Rat) / 549755813888), ((79215060489 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G035082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 3 = q11LiteralS005G035082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 2 q11LiteralS005G035082FS02 q11LiteralS005G035082FS03
    q11LiteralS005G035082FS02_exact ?_
  have hBridge1 : q11LiteralS005G035082FS03.c0 = N3.frac (-107335289626564553275490521256442637699702730188641) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS03.c1 = N3.frac (4443506449166698385677921187196586564739393510832678612402686344321) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS03.s0 = N3.frac (83765282181092513692076517544819010588019850000000) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS03.s1 = N3.frac (-5414428274738310554312510936257211881257571001142378672463800000000) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS03.v.lo = N3.frac (-89757440467) (274877906944) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS03.v.hi = N3.frac (-359029761861) (1099511627776) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS03.d.lo = N3.frac (39607530241) (549755813888) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS03.d.hi = N3.frac (79215060489) (1099511627776) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS02.c0 = N3.frac (2392472231188000875650303255287361) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS02.c1 = N3.frac (-107335289626564553275490521256442637699702730188641) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS02.s0 = N3.frac (-1131555092710466627305287900000000) (2646571424474443280650303255287361) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS02.s1 = N3.frac (83765282181092513692076517544819010588019850000000) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS02.v.lo = N3.frac (-308144999727) (1099511627776) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS02.v.hi = N3.frac (-154072499861) (549755813888) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS02.d.lo = N3.frac (-19958756963) (549755813888) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS02.d.hi = N3.frac (-19958756961) (549755813888) := by simp only [q11LiteralS005G035082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (-107335289626564553275490521256442637699702730188641 : Int) * (7004340304844683833980905891309635481233448114605498612402686344321 : Int) = (10775355090077475449090577111786867804349327974494972224805372688642 : Int) * 51444838657288481 * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS02.c1) = N3.frac (10775355090077475449090577111786867804349327974494972224805372688642) (7004340304844683833980905891309635481233448114605498612402686344321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((10775355090077475449090577111786867804349327974494972224805372688642 : Int) * 2646571424474443280650303255287361 - (2392472231188000875650303255287361 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321) * (7004340304844683833980905891309635481233448114605498612402686344321 : Int) = (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS02.c1) - q11LiteralS005G035082FS02.c0) = N3.frac (4443506449166698385677921187196586564739393510832678612402686344321) (7004340304844683833980905891309635481233448114605498612402686344321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (83765282181092513692076517544819010588019850000000 : Int) * (7004340304844683833980905891309635481233448114605498612402686344321 : Int) = (-8409169648324360946266455853806047857179756001713568008695700000000 : Int) * 51444838657288481 * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS02.s1) = N3.frac (-8409169648324360946266455853806047857179756001713568008695700000000) (7004340304844683833980905891309635481233448114605498612402686344321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2646571424474443280650303255287361 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-8409169648324360946266455853806047857179756001713568008695700000000 : Int) * 2646571424474443280650303255287361 - (-1131555092710466627305287900000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321) * (7004340304844683833980905891309635481233448114605498612402686344321 : Int) = (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 * 2646571424474443280650303255287361 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS02.s1) - q11LiteralS005G035082FS02.s0) = N3.frac (-5414428274738310554312510936257211881257571001142378672463800000000) (7004340304844683833980905891309635481233448114605498612402686344321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (83765282181092513692076517544819010588019850000000 : Int) * (136152439927077881164056432878425448949702730188641 : Int) = (251295846543277541076229552634457031764059550000000 : Int) * 1 * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) = N3.frac (251295846543277541076229552634457031764059550000000) (136152439927077881164056432878425448949702730188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (136152439927077881164056432878425448949702730188641 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-107335289626564553275490521256442637699702730188641 : Int) * 1 < (0 : Int) * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge70 : q11LiteralS005G035082FS02.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (149701190849895455857816778217281650486551238421024001455292416 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-107335289626564553275490521256442637699702730188641 : Int) * (64546194869 : Int) * (149701190849895455857816778217281650486551238421024001455292416 : Int) = (-6928084520556789894727743426580733214685378326127351116283029 : Int) * 136152439927077881164056432878425448949702730188641 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (-6928084520556789894727743426580733214685378326127351116283029) (149701190849895455857816778217281650486551238421024001455292416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (149701190849895455857816778217281650486551238421024001455292416 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (37425297712473863964454194554320412621637809605256000363823104 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-308144999727 : Int) * 149701190849895455857816778217281650486551238421024001455292416 + (-6928084520556789894727743426580733214685378326127351116283029 : Int) * 1099511627776) * (37425297712473863964454194554320412621637809605256000363823104 : Int) = (-12220694521179146871483412844528934251370344639209321679946009 : Int) * 1099511627776 * 149701190849895455857816778217281650486551238421024001455292416 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS02.v.lo + (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-12220694521179146871483412844528934251370344639209321679946009) (37425297712473863964454194554320412621637809605256000363823104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (37425297712473863964454194554320412621637809605256000363823104 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-107335289626564553275490521256442637699702730188641 : Int) * (16136548717 : Int) * (37425297712473863964454194554320412621637809605256000363823104 : Int) = (-1732021130112363651275294718326310673357233922106912096523597 : Int) * 136152439927077881164056432878425448949702730188641 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (-1732021130112363651275294718326310673357233922106912096523597) (37425297712473863964454194554320412621637809605256000363823104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (37425297712473863964454194554320412621637809605256000363823104 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (74850595424947727928908389108640825243275619210512000727646208 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-154072499861 : Int) * 37425297712473863964454194554320412621637809605256000363823104 + (-1732021130112363651275294718326310673357233922106912096523597 : Int) * 549755813888) * (74850595424947727928908389108640825243275619210512000727646208 : Int) = (-24441389041964244998335848709509982159916404337194535169326095 : Int) * 549755813888 * 37425297712473863964454194554320412621637809605256000363823104 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS02.v.hi + (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-24441389041964244998335848709509982159916404337194535169326095) (74850595424947727928908389108640825243275619210512000727646208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (136152439927077881164056432878425448949702730188641 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 136152439927077881164056432878425448949702730188641 ≤ (251295846543277541076229552634457031764059550000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (292385138378702062222298394955628223606545387541062502842368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (251295846543277541076229552634457031764059550000000 : Int) * (16136548717 : Int) * (292385138378702062222298394955628223606545387541062502842368 : Int) = (31680059922854328831473021771570559264874713892688260546875 : Int) * 136152439927077881164056432878425448949702730188641 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (31680059922854328831473021771570559264874713892688260546875) (292385138378702062222298394955628223606545387541062502842368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (292385138378702062222298394955628223606545387541062502842368 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (74850595424947727928908389108640825243275619210512000727646208 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-19958756963 : Int) * 292385138378702062222298394955628223606545387541062502842368 + (31680059922854328831473021771570559264874713892688260546875 : Int) * 549755813888) * (74850595424947727928908389108640825243275619210512000727646208 : Int) = (5392661881826703307930695698484847110106646353595545837742717 : Int) * 549755813888 * 292385138378702062222298394955628223606545387541062502842368 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (5392661881826703307930695698484847110106646353595545837742717) (74850595424947727928908389108640825243275619210512000727646208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1169540553514808248889193579822512894426181550164250011369472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (251295846543277541076229552634457031764059550000000 : Int) * (64546194869 : Int) * (1169540553514808248889193579822512894426181550164250011369472 : Int) = (126720239693380564127011442875940280439455551131409757421875 : Int) * 136152439927077881164056432878425448949702730188641 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (126720239693380564127011442875940280439455551131409757421875) (1169540553514808248889193579822512894426181550164250011369472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1169540553514808248889193579822512894426181550164250011369472 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (74850595424947727928908389108640825243275619210512000727646208 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-19958756961 : Int) * 1169540553514808248889193579822512894426181550164250011369472 + (126720239693380564127011442875940280439455551131409757421875 : Int) * 549755813888) * (74850595424947727928908389108640825243275619210512000727646208 : Int) = (5392661882224656111056490231351074752180725767376981073119999 : Int) * 549755813888 * 1169540553514808248889193579822512894426181550164250011369472 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (5392661882224656111056490231351074752180725767376981073119999) (74850595424947727928908389108640825243275619210512000727646208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (37425297712473863964454194554320412621637809605256000363823104 : Nat) := by decide +kernel
  have hInt116 : (-359029761868 : Int) * 37425297712473863964454194554320412621637809605256000363823104 ≤ (-12220694521179146871483412844528934251370344639209321679946009 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-12220694521179146871483412844528934251370344639209321679946009 : Int) * 1099511627776 < ((-359029761868 : Int) + 1) * 37425297712473863964454194554320412621637809605256000363823104 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS02.v.lo + (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-359029761868) 1099511627776 := root129_rdn_cert (-359029761868 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (74850595424947727928908389108640825243275619210512000727646208 : Nat) := by decide +kernel
  have hInt120 : ((-359029761861 : Int) - 1) * 74850595424947727928908389108640825243275619210512000727646208 < (-24441389041964244998335848709509982159916404337194535169326095 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-24441389041964244998335848709509982159916404337194535169326095 : Int) * 1099511627776 ≤ (-359029761861 : Int) * 74850595424947727928908389108640825243275619210512000727646208 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS02.v.hi + (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-359029761861) 1099511627776 := root129_rup_cert (-359029761861 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (74850595424947727928908389108640825243275619210512000727646208 : Nat) := by decide +kernel
  have hInt124 : (79215060482 : Int) * 74850595424947727928908389108640825243275619210512000727646208 ≤ (5392661881826703307930695698484847110106646353595545837742717 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (5392661881826703307930695698484847110106646353595545837742717 : Int) * 1099511627776 < ((79215060482 : Int) + 1) * 74850595424947727928908389108640825243275619210512000727646208 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (79215060482) 1099511627776 := root129_rdn_cert (79215060482 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (74850595424947727928908389108640825243275619210512000727646208 : Nat) := by decide +kernel
  have hInt128 : ((79215060489 : Int) - 1) * 74850595424947727928908389108640825243275619210512000727646208 < (5392661882224656111056490231351074752180725767376981073119999 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (5392661882224656111056490231351074752180725767376981073119999 : Int) * 1099511627776 ≤ (79215060489 : Int) * 74850595424947727928908389108640825243275619210512000727646208 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (79215060489) 1099511627776 := root129_rup_cert (79215060489 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-107335289626564553275490521256442637699702730188641 : Int) * 136152439927077881164056432878425448949702730188641 = (-107335289626564553275490521256442637699702730188641 : Int) * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS02.c1 = q11LiteralS005G035082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 = (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS02.c1) - q11LiteralS005G035082FS02.c0) = q11LiteralS005G035082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (83765282181092513692076517544819010588019850000000 : Int) * 136152439927077881164056432878425448949702730188641 = (83765282181092513692076517544819010588019850000000 : Int) * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS02.s1 = q11LiteralS005G035082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 = (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS02.s1) - q11LiteralS005G035082FS02.s0) = q11LiteralS005G035082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-359029761868 : Int) * 274877906944 = (-89757440467 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS02.v.lo + (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G035082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-359029761861 : Int) * 1099511627776 = (-359029761861 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS02.v.hi + (q11LiteralS005G035082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G035082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (79215060482 : Int) * 549755813888 = (39607530241 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G035082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (79215060489 : Int) * 1099511627776 = (79215060489 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G035082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G035082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G035082FS04 : FS := ⟨((4443506449166698385677921187196586564739393510832678612402686344321 : Rat) / 7004340304844683833980905891309635481233448114605498612402686344321), ((-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Rat) / 360337156883477574378805776834235621473968184560922427665643086942175532576193066401), ((-5414428274738310554312510936257211881257571001142378672463800000000 : Rat) / 7004340304844683833980905891309635481233448114605498612402686344321), ((321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Rat) / 360337156883477574378805776834235621473968184560922427665643086942175532576193066401), ⟨((-348529313465 : Rat) / 1099511627776), ((-21783082091 : Rat) / 68719476736)⟩, ⟨((14017863437 : Rat) / 549755813888), ((28035726885 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G035082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 4 = q11LiteralS005G035082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 3 q11LiteralS005G035082FS03 q11LiteralS005G035082FS04
    q11LiteralS005G035082FS03_exact ?_
  have hBridge1 : q11LiteralS005G035082FS04.c0 = N3.frac (4443506449166698385677921187196586564739393510832678612402686344321) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS04.c1 = N3.frac (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS04.s0 = N3.frac (-5414428274738310554312510936257211881257571001142378672463800000000) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS04.s1 = N3.frac (321861905160382938586828640720499616567500667765530973510424180268659536859750000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS04.v.lo = N3.frac (-348529313465) (1099511627776) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS04.v.hi = N3.frac (-21783082091) (68719476736) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS04.d.lo = N3.frac (14017863437) (549755813888) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS04.d.hi = N3.frac (28035726885) (1099511627776) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS03.c0 = N3.frac (-107335289626564553275490521256442637699702730188641) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS03.c1 = N3.frac (4443506449166698385677921187196586564739393510832678612402686344321) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS03.s0 = N3.frac (83765282181092513692076517544819010588019850000000) (136152439927077881164056432878425448949702730188641) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS03.s1 = N3.frac (-5414428274738310554312510936257211881257571001142378672463800000000) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS03.v.lo = N3.frac (-89757440467) (274877906944) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS03.v.hi = N3.frac (-359029761861) (1099511627776) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS03.d.lo = N3.frac (39607530241) (549755813888) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS03.d.hi = N3.frac (79215060489) (1099511627776) := by simp only [q11LiteralS005G035082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) = (-446082178577086529500895343750986618280462802034123339304172004250708565152386132802 : Int) * 51444838657288481 * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS03.c1) = N3.frac (-446082178577086529500895343750986618280462802034123339304172004250708565152386132802) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-446082178577086529500895343750986618280462802034123339304172004250708565152386132802 : Int) * 136152439927077881164056432878425448949702730188641 - (-107335289626564553275490521256442637699702730188641 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401) * (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) = (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS03.c1) - q11LiteralS005G035082FS03.c0) = N3.frac (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) = (543552707343900653707203009137994778599579270805561450978997688429855258975600000000 : Int) * 51444838657288481 * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS03.s1) = N3.frac (543552707343900653707203009137994778599579270805561450978997688429855258975600000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (136152439927077881164056432878425448949702730188641 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((543552707343900653707203009137994778599579270805561450978997688429855258975600000000 : Int) * 136152439927077881164056432878425448949702730188641 - (83765282181092513692076517544819010588019850000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401) * (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) = (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 * 136152439927077881164056432878425448949702730188641 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS03.s1) - q11LiteralS005G035082FS03.s0) = N3.frac (321861905160382938586828640720499616567500667765530973510424180268659536859750000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * (7004340304844683833980905891309635481233448114605498612402686344321 : Int) = (-21657713098953242217250043745028847525030284004569514689855200000000 : Int) * 1 * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) = N3.frac (-21657713098953242217250043745028847525030284004569514689855200000000) (7004340304844683833980905891309635481233448114605498612402686344321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (7004340304844683833980905891309635481233448114605498612402686344321 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 ≤ (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G035082FS03.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1925338402519205595290104594664231360101048409186782494850746741209887380865024 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * (4137988479 : Int) * (1925338402519205595290104594664231360101048409186782494850746741209887380865024 : Int) = (18387178493013997070403136477289477513017797985272985794832022601450925077759 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 * 274877906944 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (18387178493013997070403136477289477513017797985272985794832022601450925077759) (1925338402519205595290104594664231360101048409186782494850746741209887380865024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1925338402519205595290104594664231360101048409186782494850746741209887380865024 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (481334600629801398822526148666057840025262102296695623712686685302471845216256 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-89757440467 : Int) * 1925338402519205595290104594664231360101048409186782494850746741209887380865024 + (18387178493013997070403136477289477513017797985272985794832022601450925077759 : Int) * 274877906944) * (481334600629801398822526148666057840025262102296695623712686685302471845216256 : Int) = (-152576119857422835959893833919166175464316079222640862274688301194953773990037 : Int) * 274877906944 * 1925338402519205595290104594664231360101048409186782494850746741209887380865024 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS03.v.lo + (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-152576119857422835959893833919166175464316079222640862274688301194953773990037) (481334600629801398822526148666057840025262102296695623712686685302471845216256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (7701353610076822381160418378656925440404193636747129979402986964839549523460096 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * (16551953917 : Int) * (7701353610076822381160418378656925440404193636747129979402986964839549523460096 : Int) = (73548713976499494730779244294835831239267778505831336690160769018206386655357 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (73548713976499494730779244294835831239267778505831336690160769018206386655357) (7701353610076822381160418378656925440404193636747129979402986964839549523460096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (7701353610076822381160418378656925440404193636747129979402986964839549523460096 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (962669201259602797645052297332115680050524204593391247425373370604943690432512 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-359029761861 : Int) * 7701353610076822381160418378656925440404193636747129979402986964839549523460096 + (73548713976499494730779244294835831239267778505831336690160769018206386655357 : Int) * 1099511627776) * (962669201259602797645052297332115680050524204593391247425373370604943690432512 : Int) = (-305152239708161435846902732185389318125336654078610033260242706277504861635753 : Int) * 1099511627776 * 7701353610076822381160418378656925440404193636747129979402986964839549523460096 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS03.v.hi + (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-305152239708161435846902732185389318125336654078610033260242706277504861635753) (962669201259602797645052297332115680050524204593391247425373370604943690432512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (7004340304844683833980905891309635481233448114605498612402686344321 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-21657713098953242217250043745028847525030284004569514689855200000000 : Int) * 1 < (0 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (3760426567420323428300985536453576875197360174192934560255364728925561290752 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-21657713098953242217250043745028847525030284004569514689855200000000 : Int) * (16551953917 : Int) * (3760426567420323428300985536453576875197360174192934560255364728925561290752 : Int) = (-175037826739004553768389466081031045932578498473172277621844637599032421875 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-175037826739004553768389466081031045932578498473172277621844637599032421875) (3760426567420323428300985536453576875197360174192934560255364728925561290752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (3760426567420323428300985536453576875197360174192934560255364728925561290752 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (3850676805038411190580209189328462720202096818373564989701493482419774761730048 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((39607530241 : Int) * 3760426567420323428300985536453576875197360174192934560255364728925561290752 + (-175037826739004553768389466081031045932578498473172277621844637599032421875 : Int) * 549755813888) * (3850676805038411190580209189328462720202096818373564989701493482419774761730048 : Int) = (98185885861650310703651740239645655382680001743413307790854028150922546111361 : Int) * 549755813888 * 3760426567420323428300985536453576875197360174192934560255364728925561290752 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (98185885861650310703651740239645655382680001743413307790854028150922546111361) (3850676805038411190580209189328462720202096818373564989701493482419774761730048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (940106641855080857075246384113394218799340043548233640063841182231390322688 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-21657713098953242217250043745028847525030284004569514689855200000000 : Int) * (4137988479 : Int) * (940106641855080857075246384113394218799340043548233640063841182231390322688 : Int) = (-43759456682107374636072800819909855752550282879397771065059607313594140625 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-43759456682107374636072800819909855752550282879397771065059607313594140625) (940106641855080857075246384113394218799340043548233640063841182231390322688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (940106641855080857075246384113394218799340043548233640063841182231390322688 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (7701353610076822381160418378656925440404193636747129979402986964839549523460096 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((79215060489 : Int) * 940106641855080857075246384113394218799340043548233640063841182231390322688 + (-43759456682107374636072800819909855752550282879397771065059607313594140625 : Int) * 1099511627776) * (7701353610076822381160418378656925440404193636747129979402986964839549523460096 : Int) = (196371771793988716640169509534407695749556299380491036388516061278519096632969 : Int) * 1099511627776 * 940106641855080857075246384113394218799340043548233640063841182231390322688 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (196371771793988716640169509534407695749556299380491036388516061278519096632969) (7701353610076822381160418378656925440404193636747129979402986964839549523460096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (481334600629801398822526148666057840025262102296695623712686685302471845216256 : Nat) := by decide +kernel
  have hInt116 : (-348529313465 : Int) * 481334600629801398822526148666057840025262102296695623712686685302471845216256 ≤ (-152576119857422835959893833919166175464316079222640862274688301194953773990037 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-152576119857422835959893833919166175464316079222640862274688301194953773990037 : Int) * 1099511627776 < ((-348529313465 : Int) + 1) * 481334600629801398822526148666057840025262102296695623712686685302471845216256 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS03.v.lo + (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-348529313465) 1099511627776 := root129_rdn_cert (-348529313465 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (962669201259602797645052297332115680050524204593391247425373370604943690432512 : Nat) := by decide +kernel
  have hInt120 : ((-348529313456 : Int) - 1) * 962669201259602797645052297332115680050524204593391247425373370604943690432512 < (-305152239708161435846902732185389318125336654078610033260242706277504861635753 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-305152239708161435846902732185389318125336654078610033260242706277504861635753 : Int) * 1099511627776 ≤ (-348529313456 : Int) * 962669201259602797645052297332115680050524204593391247425373370604943690432512 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS03.v.hi + (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-348529313456) 1099511627776 := root129_rup_cert (-348529313456 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (3850676805038411190580209189328462720202096818373564989701493482419774761730048 : Nat) := by decide +kernel
  have hInt124 : (28035726874 : Int) * 3850676805038411190580209189328462720202096818373564989701493482419774761730048 ≤ (98185885861650310703651740239645655382680001743413307790854028150922546111361 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (98185885861650310703651740239645655382680001743413307790854028150922546111361 : Int) * 1099511627776 < ((28035726874 : Int) + 1) * 3850676805038411190580209189328462720202096818373564989701493482419774761730048 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (28035726874) 1099511627776 := root129_rdn_cert (28035726874 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (7701353610076822381160418378656925440404193636747129979402986964839549523460096 : Nat) := by decide +kernel
  have hInt128 : ((28035726885 : Int) - 1) * 7701353610076822381160418378656925440404193636747129979402986964839549523460096 < (196371771793988716640169509534407695749556299380491036388516061278519096632969 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (196371771793988716640169509534407695749556299380491036388516061278519096632969 : Int) * 1099511627776 ≤ (28035726885 : Int) * 7701353610076822381160418378656925440404193636747129979402986964839549523460096 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (28035726885) 1099511627776 := root129_rup_cert (28035726885 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 = (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS03.c1 = q11LiteralS005G035082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 = (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS03.c1) - q11LiteralS005G035082FS03.c0) = q11LiteralS005G035082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 = (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS03.s1 = q11LiteralS005G035082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 = (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS03.s1) - q11LiteralS005G035082FS03.s0) = q11LiteralS005G035082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-348529313465 : Int) * 1099511627776 = (-348529313465 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS03.v.lo + (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G035082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-348529313456 : Int) * 68719476736 = (-21783082091 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS03.v.hi + (q11LiteralS005G035082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G035082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (28035726874 : Int) * 549755813888 = (14017863437 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G035082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (28035726885 : Int) * 1099511627776 = (28035726885 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G035082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G035082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G035082FS05 : FS := ⟨((-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Rat) / 360337156883477574378805776834235621473968184560922427665643086942175532576193066401), ((4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Rat) / 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881), ((321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Rat) / 360337156883477574378805776834235621473968184560922427665643086942175532576193066401), ((-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Rat) / 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881), ⟨((-173412531261 : Rat) / 549755813888), ((-346825062511 : Rat) / 1099511627776)⟩, ⟨((11106901259 : Rat) / 1099511627776), ((11106901275 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G035082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 5 = q11LiteralS005G035082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 4 q11LiteralS005G035082FS04 q11LiteralS005G035082FS05
    q11LiteralS005G035082FS04_exact ?_
  have hBridge1 : q11LiteralS005G035082FS05.c0 = N3.frac (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS05.c1 = N3.frac (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS05.s0 = N3.frac (321861905160382938586828640720499616567500667765530973510424180268659536859750000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS05.s1 = N3.frac (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS05.v.lo = N3.frac (-173412531261) (549755813888) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS05.v.hi = N3.frac (-346825062511) (1099511627776) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS05.d.lo = N3.frac (11106901259) (1099511627776) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS05.d.hi = N3.frac (11106901275) (1099511627776) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS04.c0 = N3.frac (4443506449166698385677921187196586564739393510832678612402686344321) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS04.c1 = N3.frac (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS04.s0 = N3.frac (-5414428274738310554312510936257211881257571001142378672463800000000) (7004340304844683833980905891309635481233448114605498612402686344321) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS04.s1 = N3.frac (321861905160382938586828640720499616567500667765530973510424180268659536859750000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS04.v.lo = N3.frac (-348529313465) (1099511627776) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS04.v.hi = N3.frac (-21783082091) (68719476736) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS04.d.lo = N3.frac (14017863437) (549755813888) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS04.d.hi = N3.frac (28035726885) (1099511627776) := by simp only [q11LiteralS005G035082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) = (16264299093172925548034228461616346925397425926968533148107161127495093298186381884124290830890853762 : Int) * 51444838657288481 * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS04.c1) = N3.frac (16264299093172925548034228461616346925397425926968533148107161127495093298186381884124290830890853762) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((16264299093172925548034228461616346925397425926968533148107161127495093298186381884124290830890853762 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 - (4443506449166698385677921187196586564739393510832678612402686344321 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) * (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) = (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS04.c1) - q11LiteralS005G035082FS04.c0) = N3.frac (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) = (-32311612798905816709927951273557130798279501236235194162859101553972218088575157718417175079500000000 : Int) * 51444838657288481 * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS04.s1) = N3.frac (-32311612798905816709927951273557130798279501236235194162859101553972218088575157718417175079500000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7004340304844683833980905891309635481233448114605498612402686344321 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-32311612798905816709927951273557130798279501236235194162859101553972218088575157718417175079500000000 : Int) * 7004340304844683833980905891309635481233448114605498612402686344321 - (-5414428274738310554312510936257211881257571001142378672463800000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) * (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) = (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 * 7004340304844683833980905891309635481233448114605498612402686344321 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS04.s1) - q11LiteralS005G035082FS04.s0) = N3.frac (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) = (1609309525801914692934143203602498082837503338827654867552120901343297684298750000000 : Int) * 1 * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) = N3.frac (1609309525801914692934143203602498082837503338827654867552120901343297684298750000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 1 < (0 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge70 : q11LiteralS005G035082FS04.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * (-1895249109 : Int) * (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 : Int) = (307052469829680416186792646403713072814987511048143448320096302836641385761974133708473086709 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (307052469829680416186792646403713072814987511048143448320096302836641385761974133708473086709) (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-348529313465 : Int) * 198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 + (307052469829680416186792646403713072814987511048143448320096302836641385761974133708473086709 : Int) * 1099511627776) * (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) = (-124973956964869077167595065953804716114739767712174419284787515054006461750777363968616742216047 : Int) * 1099511627776 * 198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS04.v.lo + (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-124973956964869077167595065953804716114739767712174419284787515054006461750777363968616742216047) (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * (-3790498219 : Int) * (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) = (614104939821372500587317937378104926201670873406663379211668357951341910206092549993139239819 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (614104939821372500587317937378104926201670873406663379211668357951341910206092549993139239819) (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-21783082091 : Int) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 + (614104939821372500587317937378104926201670873406663379211668357951341910206092549993139239819 : Int) * 68719476736) * (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) = (-124973956961464031087430035139824785342659951267598329141167737452737614829615639892854811552037 : Int) * 68719476736 * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS04.v.hi + (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-124973956961464031087430035139824785342659951267598329141167737452737614829615639892854811552037) (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 ≤ (1609309525801914692934143203602498082837503338827654867552120901343297684298750000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (3095272608696314929412756654077832814777857336067307892833725362450257111012263696748502843392 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1609309525801914692934143203602498082837503338827654867552120901343297684298750000000 : Int) * (-3790498219 : Int) * (3095272608696314929412756654077832814777857336067307892833725362450257111012263696748502843392 : Int) = (-47656913213842907737162513262079870054269303689318588464085899736050348280634657335361328125 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-47656913213842907737162513262079870054269303689318588464085899736050348280634657335361328125) (3095272608696314929412756654077832814777857336067307892833725362450257111012263696748502843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (3095272608696314929412756654077832814777857336067307892833725362450257111012263696748502843392 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((14017863437 : Int) * 3095272608696314929412756654077832814777857336067307892833725362450257111012263696748502843392 + (-47656913213842907737162513262079870054269303689318588464085899736050348280634657335361328125 : Int) * 549755813888) * (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 : Int) = (2001114610783487064115708638035901444629675225541432736065997906431312241375201132692366080237 : Int) * 549755813888 * 3095272608696314929412756654077832814777857336067307892833725362450257111012263696748502843392 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (2001114610783487064115708638035901444629675225541432736065997906431312241375201132692366080237) (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1547636304348157464706378327038916407388928668033653946416862681225128555506131848374251421696 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1609309525801914692934143203602498082837503338827654867552120901343297684298750000000 : Int) * (-1895249109 : Int) * (1547636304348157464706378327038916407388928668033653946416862681225128555506131848374251421696 : Int) = (-23828456600635088533417527361765938138062393708575296814747423041649701869445072088388671875 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-23828456600635088533417527361765938138062393708575296814747423041649701869445072088388671875) (1547636304348157464706378327038916407388928668033653946416862681225128555506131848374251421696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (1547636304348157464706378327038916407388928668033653946416862681225128555506131848374251421696 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((28035726885 : Int) * 1547636304348157464706378327038916407388928668033653946416862681225128555506131848374251421696 + (-23828456600635088533417527361765938138062393708575296814747423041649701869445072088388671875 : Int) * 1099511627776) * (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Int) = (4002229227139992379751585287172809638038440370134018841129797384736819340457630808021605890885 : Int) * 1099511627776 * 1547636304348157464706378327038916407388928668033653946416862681225128555506131848374251421696 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (4002229227139992379751585287172809638038440370134018841129797384736819340457630808021605890885) (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Nat) := by decide +kernel
  have hInt116 : (-346825062522 : Int) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 ≤ (-124973956964869077167595065953804716114739767712174419284787515054006461750777363968616742216047 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-124973956964869077167595065953804716114739767712174419284787515054006461750777363968616742216047 : Int) * 1099511627776 < ((-346825062522 : Int) + 1) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS04.v.lo + (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-346825062522) 1099511627776 := root129_rdn_cert (-346825062522 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Nat) := by decide +kernel
  have hInt120 : ((-346825062511 : Int) - 1) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 < (-124973956961464031087430035139824785342659951267598329141167737452737614829615639892854811552037 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-124973956961464031087430035139824785342659951267598329141167737452737614829615639892854811552037 : Int) * 1099511627776 ≤ (-346825062511 : Int) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS04.v.hi + (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-346825062511) 1099511627776 := root129_rup_cert (-346825062511 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 : Nat) := by decide +kernel
  have hInt124 : (11106901259 : Int) * 198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 ≤ (2001114610783487064115708638035901444629675225541432736065997906431312241375201132692366080237 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (2001114610783487064115708638035901444629675225541432736065997906431312241375201132692366080237 : Int) * 1099511627776 < ((11106901259 : Int) + 1) * 198097446956564155482416425860981300145782869508307705141358423196816455104784876591904181977088 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (11106901259) 1099511627776 := root129_rdn_cert (11106901259 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 : Nat) := by decide +kernel
  have hInt128 : ((11106901275 : Int) - 1) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 < (4002229227139992379751585287172809638038440370134018841129797384736819340457630808021605890885 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (4002229227139992379751585287172809638038440370134018841129797384736819340457630808021605890885 : Int) * 1099511627776 ≤ (11106901275 : Int) * 396194893913128310964832851721962600291565739016615410282716846393632910209569753183808363954176 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (11106901275) 1099511627776 := root129_rup_cert (11106901275 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 = (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS04.c1 = q11LiteralS005G035082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 = (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS04.c1) - q11LiteralS005G035082FS04.c0) = q11LiteralS005G035082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 = (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS04.s1 = q11LiteralS005G035082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 = (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS04.s1) - q11LiteralS005G035082FS04.s0) = q11LiteralS005G035082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-346825062522 : Int) * 549755813888 = (-173412531261 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS04.v.lo + (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G035082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-346825062511 : Int) * 1099511627776 = (-346825062511 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS04.v.hi + (q11LiteralS005G035082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G035082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (11106901259 : Int) * 1099511627776 = (11106901259 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G035082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (11106901275 : Int) * 1099511627776 = (11106901275 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G035082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G035082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G035082FS06 : FS := ⟨((4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Rat) / 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881), ((-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Rat) / 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761), ((-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Rat) / 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881), ((953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Rat) / 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761), ⟨((-348920623307 : Rat) / 1099511627776), ((-348920623295 : Rat) / 1099511627776)⟩, ⟨((3831411681 : Rat) / 68719476736), ((30651293459 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G035082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 6 = q11LiteralS005G035082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 5 q11LiteralS005G035082FS05 q11LiteralS005G035082FS06
    q11LiteralS005G035082FS05_exact ?_
  have hBridge1 : q11LiteralS005G035082FS06.c0 = N3.frac (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS06.c1 = N3.frac (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS06.s0 = N3.frac (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS06.s1 = N3.frac (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS06.v.lo = N3.frac (-348920623307) (1099511627776) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS06.v.hi = N3.frac (-348920623295) (1099511627776) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS06.d.lo = N3.frac (3831411681) (68719476736) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS06.d.hi = N3.frac (30651293459) (549755813888) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS05.c0 = N3.frac (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS05.c1 = N3.frac (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS05.s0 = N3.frac (321861905160382938586828640720499616567500667765530973510424180268659536859750000000) (360337156883477574378805776834235621473968184560922427665643086942175532576193066401) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS05.s1 = N3.frac (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS05.v.lo = N3.frac (-173412531261) (549755813888) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS05.v.hi = N3.frac (-346825062511) (1099511627776) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS05.d.lo = N3.frac (11106901259) (1099511627776) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS05.d.hi = N3.frac (11106901275) (1099511627776) := by simp only [q11LiteralS005G035082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) = (-452179390921973816305748081818067662187204317338271594014273546164375829680169017983391293237289263678757702018115522 : Int) * 51444838657288481 * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS05.c1) = N3.frac (-452179390921973816305748081818067662187204317338271594014273546164375829680169017983391293237289263678757702018115522) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-452179390921973816305748081818067662187204317338271594014273546164375829680169017983391293237289263678757702018115522 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 - (-162011668213732644570678780571695851310376482571475752278059138682144282576193066401 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) * (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) = (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS05.c1) - q11LiteralS005G035082FS05.c0) = N3.frac (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) = (1805201319443622544055980910265694894384038403329549258908617316332736427999533742495157608410388423978731087400000000 : Int) * 51444838657288481 * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS05.s1) = N3.frac (1805201319443622544055980910265694894384038403329549258908617316332736427999533742495157608410388423978731087400000000) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (360337156883477574378805776834235621473968184560922427665643086942175532576193066401 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1805201319443622544055980910265694894384038403329549258908617316332736427999533742495157608410388423978731087400000000 : Int) * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 - (321861905160382938586828640720499616567500667765530973510424180268659536859750000000 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) * (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) = (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 * 360337156883477574378805776834235621473968184560922427665643086942175532576193066401 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS05.s1) - q11LiteralS005G035082FS05.s0) = N3.frac (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) = (-107891649882701662832005525982054456014013005824557586261325190017852156234236567786301830286200000000 : Int) * 1 * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) = N3.frac (-107891649882701662832005525982054456014013005824557586261325190017852156234236567786301830286200000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 ≤ (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G035082FS05.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (10191091197101206015457851613042508270642692047256730400085739574255032908190582812749250120198968541011748323328 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * (-4312205189 : Int) * (10191091197101206015457851613042508270642692047256730400085739574255032908190582812749250120198968541011748323328 : Int) = (-19423215295159271455496791451367744427725629197541301318248202826813933194287155702425509886093830542568285509 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (-19423215295159271455496791451367744427725629197541301318248202826813933194287155702425509886093830542568285509) (10191091197101206015457851613042508270642692047256730400085739574255032908190582812749250120198968541011748323328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (10191091197101206015457851613042508270642692047256730400085739574255032908190582812749250120198968541011748323328 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5095545598550603007728925806521254135321346023628365200042869787127516454095291406374625060099484270505874161664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-173412531261 : Int) * 10191091197101206015457851613042508270642692047256730400085739574255032908190582812749250120198968541011748323328 + (-19423215295159271455496791451367744427725629197541301318248202826813933194287155702425509886093830542568285509 : Int) * 549755813888) * (5095545598550603007728925806521254135321346023628365200042869787127516454095291406374625060099484270505874161664 : Int) = (-1617027870755852687727375911918309171517950711202825063294063092191439974277588571455326166275367125891735256225 : Int) * 549755813888 * 10191091197101206015457851613042508270642692047256730400085739574255032908190582812749250120198968541011748323328 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS05.v.lo + (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-1617027870755852687727375911918309171517950711202825063294063092191439974277588571455326166275367125891735256225) (5095545598550603007728925806521254135321346023628365200042869787127516454095291406374625060099484270505874161664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * (-8624410377 : Int) * (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) = (-38846430585814301010653141691996805833248776548450413261441762047185092631498826100460242160138015669691144137 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (-38846430585814301010653141691996805833248776548450413261441762047185092631498826100460242160138015669691144137) (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2547772799275301503864462903260627067660673011814182600021434893563758227047645703187312530049742135252937080832 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-346825062511 : Int) * 20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 + (-38846430585814301010653141691996805833248776548450413261441762047185092631498826100460242160138015669691144137 : Int) * 1099511627776) * (2547772799275301503864462903260627067660673011814182600021434893563758227047645703187312530049742135252937080832 : Int) = (-808513935351874269141262642926580611691097183801892172478566074465386778751638147864799970736047219822699487791 : Int) * 1099511627776 * 20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS05.v.hi + (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-808513935351874269141262642926580611691097183801892172478566074465386778751638147864799970736047219822699487791) (2547772799275301503864462903260627067660673011814182600021434893563758227047645703187312530049742135252937080832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-107891649882701662832005525982054456014013005824557586261325190017852156234236567786301830286200000000 : Int) * 1 < (0 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge94 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (39808949988676585997882232863447297932198015809596603125334920211933722297619464112301758282027220863327141888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-107891649882701662832005525982054456014013005824557586261325190017852156234236567786301830286200000000 : Int) * (-8624410377 : Int) * (39808949988676585997882232863447297932198015809596603125334920211933722297619464112301758282027220863327141888 : Int) = (1817386454765670026803718097658151496535827782902882594504385942502853420856201363064541842918742499799609375 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (1817386454765670026803718097658151496535827782902882594504385942502853420856201363064541842918742499799609375) (39808949988676585997882232863447297932198015809596603125334920211933722297619464112301758282027220863327141888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (39808949988676585997882232863447297932198015809596603125334920211933722297619464112301758282027220863327141888 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((11106901259 : Int) * 39808949988676585997882232863447297932198015809596603125334920211933722297619464112301758282027220863327141888 + (1817386454765670026803718097658151496535827782902882594504385942502853420856201363064541842918742499799609375 : Int) * 1099511627776) * (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) = (1136395901407187642798735564355691081860380558816745877052210876583697048622331557319943831258365549767771343179 : Int) * 1099511627776 * 39808949988676585997882232863447297932198015809596603125334920211933722297619464112301758282027220863327141888 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (1136395901407187642798735564355691081860380558816745877052210876583697048622331557319943831258365549767771343179) (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (19904474994338292998941116431723648966099007904798301562667460105966861148809732056150879141013610431663570944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-107891649882701662832005525982054456014013005824557586261325190017852156234236567786301830286200000000 : Int) * (-4312205189 : Int) * (19904474994338292998941116431723648966099007904798301562667460105966861148809732056150879141013610431663570944 : Int) = (908693227488197952740434891438456144734763946152625873252737489084752091304909427854767569688181631038671875 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 * 549755813888 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (908693227488197952740434891438456144734763946152625873252737489084752091304909427854767569688181631038671875) (19904474994338292998941116431723648966099007904798301562667460105966861148809732056150879141013610431663570944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (19904474994338292998941116431723648966099007904798301562667460105966861148809732056150879141013610431663570944 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((11106901275 : Int) * 19904474994338292998941116431723648966099007904798301562667460105966861148809732056150879141013610431663570944 + (908693227488197952740434891438456144734763946152625873252737489084752091304909427854767569688181631038671875 : Int) * 1099511627776) * (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Int) = (1136395901811679083050982046169301130781813767630076241382469014752255538044072611879291848646181706701098173275 : Int) * 1099511627776 * 19904474994338292998941116431723648966099007904798301562667460105966861148809732056150879141013610431663570944 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (1136395901811679083050982046169301130781813767630076241382469014752255538044072611879291848646181706701098173275) (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (5095545598550603007728925806521254135321346023628365200042869787127516454095291406374625060099484270505874161664 : Nat) := by decide +kernel
  have hInt116 : (-348920623307 : Int) * 5095545598550603007728925806521254135321346023628365200042869787127516454095291406374625060099484270505874161664 ≤ (-1617027870755852687727375911918309171517950711202825063294063092191439974277588571455326166275367125891735256225 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1617027870755852687727375911918309171517950711202825063294063092191439974277588571455326166275367125891735256225 : Int) * 1099511627776 < ((-348920623307 : Int) + 1) * 5095545598550603007728925806521254135321346023628365200042869787127516454095291406374625060099484270505874161664 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS05.v.lo + (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-348920623307) 1099511627776 := root129_rdn_cert (-348920623307 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2547772799275301503864462903260627067660673011814182600021434893563758227047645703187312530049742135252937080832 : Nat) := by decide +kernel
  have hInt120 : ((-348920623295 : Int) - 1) * 2547772799275301503864462903260627067660673011814182600021434893563758227047645703187312530049742135252937080832 < (-808513935351874269141262642926580611691097183801892172478566074465386778751638147864799970736047219822699487791 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-808513935351874269141262642926580611691097183801892172478566074465386778751638147864799970736047219822699487791 : Int) * 1099511627776 ≤ (-348920623295 : Int) * 2547772799275301503864462903260627067660673011814182600021434893563758227047645703187312530049742135252937080832 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS05.v.hi + (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-348920623295) 1099511627776 := root129_rup_cert (-348920623295 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Nat) := by decide +kernel
  have hInt124 : (61302586896 : Int) * 20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 ≤ (1136395901407187642798735564355691081860380558816745877052210876583697048622331557319943831258365549767771343179 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1136395901407187642798735564355691081860380558816745877052210876583697048622331557319943831258365549767771343179 : Int) * 1099511627776 < ((61302586896 : Int) + 1) * 20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (61302586896) 1099511627776 := root129_rdn_cert (61302586896 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 : Nat) := by decide +kernel
  have hInt128 : ((61302586918 : Int) - 1) * 20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 < (1136395901811679083050982046169301130781813767630076241382469014752255538044072611879291848646181706701098173275 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (1136395901811679083050982046169301130781813767630076241382469014752255538044072611879291848646181706701098173275 : Int) * 1099511627776 ≤ (61302586918 : Int) * 20382182394202412030915703226085016541285384094513460800171479148510065816381165625498500240397937082023496646656 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (61302586918) 1099511627776 := root129_rup_cert (61302586918 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 = (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS05.c1 = q11LiteralS005G035082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 = (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS05.c1) - q11LiteralS005G035082FS05.c0) = q11LiteralS005G035082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 = (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS05.s1 = q11LiteralS005G035082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 = (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS05.s1) - q11LiteralS005G035082FS05.s0) = q11LiteralS005G035082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-348920623307 : Int) * 1099511627776 = (-348920623307 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS05.v.lo + (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G035082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-348920623295 : Int) * 1099511627776 = (-348920623295 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS05.v.hi + (q11LiteralS005G035082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G035082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (61302586896 : Int) * 68719476736 = (3831411681 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G035082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (61302586918 : Int) * 549755813888 = (30651293459 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G035082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G035082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G035082FS07 : FS := ⟨((-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Rat) / 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761), ((-9571283978499637852446393748788604431637364285442184240037701439082504845322208444430376772011346034146145370259025423193389031048959 : Rat) / 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041), ((953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Rat) / 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761), ((-48118093914700406376440350835351321470818330247931359142432452221594217410163388519474459950247148239915368373380649296416159600000000 : Rat) / 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041), ⟨((-87193463897 : Rat) / 274877906944), ((-348773855575 : Rat) / 1099511627776)⟩, ⟨((1215750515 : Rat) / 68719476736), ((9726004135 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G035082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 7 = q11LiteralS005G035082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S 6 q11LiteralS005G035082FS06 q11LiteralS005G035082FS07
    q11LiteralS005G035082FS06_exact ?_
  have hBridge1 : q11LiteralS005G035082FS07.c0 = N3.frac (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G035082FS07.c1 = N3.frac (-9571283978499637852446393748788604431637364285442184240037701439082504845322208444430376772011346034146145370259025423193389031048959) (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G035082FS07.s0 = N3.frac (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G035082FS07.s1 = N3.frac (-48118093914700406376440350835351321470818330247931359142432452221594217410163388519474459950247148239915368373380649296416159600000000) (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G035082FS07.v.lo = N3.frac (-87193463897) (274877906944) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G035082FS07.v.hi = N3.frac (-348773855575) (1099511627776) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G035082FS07.d.lo = N3.frac (1215750515) (68719476736) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G035082FS07.d.hi = N3.frac (9726004135) (549755813888) := by simp only [q11LiteralS005G035082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G035082FS06.c0 = N3.frac (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G035082FS06.c1 = N3.frac (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G035082FS06.s0 = N3.frac (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000) (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G035082FS06.s1 = N3.frac (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G035082FS06.v.lo = N3.frac (-348920623307) (1099511627776) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G035082FS06.v.hi = N3.frac (-348920623295) (1099511627776) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G035082FS06.d.lo = N3.frac (3831411681) (68719476736) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G035082FS06.d.hi = N3.frac (30651293459) (549755813888) := by simp only [q11LiteralS005G035082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-100389677314576962 : Int) * (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) = (2349513923861837031486641884229591545675433115101076753846572093866854196954933955011901069607487279982844044798970788613221937902082 : Int) * 51444838657288481 * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS06.c1) = N3.frac (2349513923861837031486641884229591545675433115101076753846572093866854196954933955011901069607487279982844044798970788613221937902082) (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2349513923861837031486641884229591545675433115101076753846572093866854196954933955011901069607487279982844044798970788613221937902082 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 - (4504241900340441210738683022202481846632189375054643606442773757075485304390777612049645415445426881 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) * (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) = (-9571283978499637852446393748788604431637364285442184240037701439082504845322208444430376772011346034146145370259025423193389031048959 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS06.c1) - q11LiteralS005G035082FS06.c0) = N3.frac (-9571283978499637852446393748788604431637364285442184240037701439082504845322208444430376772011346034146145370259025423193389031048959) (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-50194838657288481 : Int) * (51444838657288481 : Int) = (-100389677314576962 : Int) * 1 * 51444838657288481 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G035082C) = N3.frac (-100389677314576962) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-100389677314576962 : Int) * (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) = (-95708586834527013225372287666469781930670271295716150137865216201929246658903510277083200188154254393061159329916136268728279300000000 : Int) * 51444838657288481 * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS06.s1) = N3.frac (-95708586834527013225372287666469781930670271295716150137865216201929246658903510277083200188154254393061159329916136268728279300000000) (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-95708586834527013225372287666469781930670271295716150137865216201929246658903510277083200188154254393061159329916136268728279300000000 : Int) * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 - (-17981941647116943805334254330342409335668834304092931043554198336308692705706094631050305047700000000 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) * (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) = (-48118093914700406376440350835351321470818330247931359142432452221594217410163388519474459950247148239915368373380649296416159600000000 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 * 18537486898096551186350282683711172049957334906606284494202081212743056145319465600094645415445426881 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS06.s1) - q11LiteralS005G035082FS06.s0) = N3.frac (-48118093914700406376440350835351321470818330247931359142432452221594217410163388519474459950247148239915368373380649296416159600000000) (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) = (6673595590334747925859991043824667884937203405560335081741844788455027350915865525312542909802627731246485273550000000 : Int) * 1 * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) = N3.frac (6673595590334747925859991043824667884937203405560335081741844788455027350915865525312542909802627731246485273550000000) (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * 1 < (0 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge70 : q11LiteralS005G035082FS06.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * (-2990227647 : Int) * (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 : Int) = (69983106630854535217834109782654599635719309473858411256735451394757512958141558442187598349184374604999418489378364362118367 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 * 549755813888 := by decide +kernel
  have hBridge75 : (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (69983106630854535217834109782654599635719309473858411256735451394757512958141558442187598349184374604999418489378364362118367) (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-348920623307 : Int) * 524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 + (69983106630854535217834109782654599635719309473858411256735451394757512958141558442187598349184374604999418489378364362118367 : Int) * 1099511627776) * (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 : Int) = (-332610985448530129652332240255537895711415556249417068027425661393569344156012194586653243003155929441421705105163913142161598893 : Int) * 1099511627776 * 524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 := by decide +kernel
  have hBridge80 : (q11LiteralS005G035082FS06.v.lo + (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-332610985448530129652332240255537895711415556249417068027425661393569344156012194586653243003155929441421705105163913142161598893) (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * (-5980455295 : Int) * (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 : Int) = (139966213285113009831742747003398299978176415903053216496674018848703629691090471194861764961372839596962065603135579733294495 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (139966213285113009831742747003398299978176415903053216496674018848703629691090471194861764961372839596962065603135579733294495) (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (16383720074268264554530561788417635354905734309240087166695081256456786661569084148658441954743078429815412458711838733079937024 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-348920623295 : Int) * 1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 + (139966213285113009831742747003398299978176415903053216496674018848703629691090471194861764961372839596962065603135579733294495 : Int) * 1099511627776) * (16383720074268264554530561788417635354905734309240087166695081256456786661569084148658441954743078429815412458711838733079937024 : Int) = (-5197046647454106710030094554073850348692453090070220296654747495994035004097393676808470772464291591969356162117374813735060125 : Int) * 1099511627776 * 1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 := by decide +kernel
  have hBridge90 : (q11LiteralS005G035082FS06.v.hi + (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-5197046647454106710030094554073850348692453090070220296654747495994035004097393676808470772464291591969356162117374813735060125) (16383720074268264554530561788417635354905734309240087166695081256456786661569084148658441954743078429815412458711838733079937024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 ≤ (6673595590334747925859991043824667884937203405560335081741844788455027350915865525312542909802627731246485273550000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (8191860037134132277265280894208817677452867154620043583347540628228393330784542074329220977371539214907706229355919366539968512 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (6673595590334747925859991043824667884937203405560335081741844788455027350915865525312542909802627731246485273550000000 : Int) * (-5980455295 : Int) * (8191860037134132277265280894208817677452867154620043583347540628228393330784542074329220977371539214907706229355919366539968512 : Int) = (-311805781913328859810153522396045407063196475384963581106072449126437681173082899065338701365967440783178748471418913650390625 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-311805781913328859810153522396045407063196475384963581106072449126437681173082899065338701365967440783178748471418913650390625) (8191860037134132277265280894208817677452867154620043583347540628228393330784542074329220977371539214907706229355919366539968512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (8191860037134132277265280894208817677452867154620043583347540628228393330784542074329220977371539214907706229355919366539968512 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (65534880297073058218122247153670541419622937236960348666780325025827146646276336594633767818972313719261649834847354932319748096 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((3831411681 : Int) * 8191860037134132277265280894208817677452867154620043583347540628228393330784542074329220977371539214907706229355919366539968512 + (-311805781913328859810153522396045407063196475384963581106072449126437681173082899065338701365967440783178748471418913650390625 : Int) * 68719476736) * (65534880297073058218122247153670541419622937236960348666780325025827146646276336594633767818972313719261649834847354932319748096 : Int) = (1159410232101743577615366968667867124722481853228326263597801959787212171301121814886686445662344463159545017215361233095981241 : Int) * 68719476736 * 8191860037134132277265280894208817677452867154620043583347540628228393330784542074329220977371539214907706229355919366539968512 := by decide +kernel
  have hBridge104 : (q11LiteralS005G035082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (1159410232101743577615366968667867124722481853228326263597801959787212171301121814886686445662344463159545017215361233095981241) (65534880297073058218122247153670541419622937236960348666780325025827146646276336594633767818972313719261649834847354932319748096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (4095930018567066138632640447104408838726433577310021791673770314114196665392271037164610488685769607453853114677959683269984256 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (6673595590334747925859991043824667884937203405560335081741844788455027350915865525312542909802627731246485273550000000 : Int) * (-2990227647 : Int) * (4095930018567066138632640447104408838726433577310021791673770314114196665392271037164610488685769607453853114677959683269984256 : Int) = (-155902890930595697130331652112632113516658128766945839750066165650164759381638998943154250974731599650172859660527873725390625 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 * 549755813888 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-155902890930595697130331652112632113516658128766945839750066165650164759381638998943154250974731599650172859660527873725390625) (4095930018567066138632640447104408838726433577310021791673770314114196665392271037164610488685769607453853114677959683269984256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (4095930018567066138632640447104408838726433577310021791673770314114196665392271037164610488685769607453853114677959683269984256 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((30651293459 : Int) * 4095930018567066138632640447104408838726433577310021791673770314114196665392271037164610488685769607453853114677959683269984256 + (-155902890930595697130331652112632113516658128766945839750066165650164759381638998943154250974731599650172859660527873725390625 : Int) * 549755813888) * (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 : Int) = (9275281870640984664516247790698534789551357732265541738472983541902875447140330784768665742035102003090625879288049862642485299 : Int) * 549755813888 * 4095930018567066138632640447104408838726433577310021791673770314114196665392271037164610488685769607453853114677959683269984256 := by decide +kernel
  have hBridge114 : (q11LiteralS005G035082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (9275281870640984664516247790698534789551357732265541738472983541902875447140330784768665742035102003090625879288049862642485299) (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 : Nat) := by decide +kernel
  have hInt116 : (-348773855588 : Int) * 1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 ≤ (-332610985448530129652332240255537895711415556249417068027425661393569344156012194586653243003155929441421705105163913142161598893 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-332610985448530129652332240255537895711415556249417068027425661393569344156012194586653243003155929441421705105163913142161598893 : Int) * 1099511627776 < ((-348773855588 : Int) + 1) * 1048558084753168931489955954458728662713966995791365578668485200413234346340421385514140285103557019508186397357557678917115969536 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G035082FS06.v.lo + (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-348773855588) 1099511627776 := root129_rdn_cert (-348773855588 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (16383720074268264554530561788417635354905734309240087166695081256456786661569084148658441954743078429815412458711838733079937024 : Nat) := by decide +kernel
  have hInt120 : ((-348773855575 : Int) - 1) * 16383720074268264554530561788417635354905734309240087166695081256456786661569084148658441954743078429815412458711838733079937024 < (-5197046647454106710030094554073850348692453090070220296654747495994035004097393676808470772464291591969356162117374813735060125 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-5197046647454106710030094554073850348692453090070220296654747495994035004097393676808470772464291591969356162117374813735060125 : Int) * 1099511627776 ≤ (-348773855575 : Int) * 16383720074268264554530561788417635354905734309240087166695081256456786661569084148658441954743078429815412458711838733079937024 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G035082FS06.v.hi + (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-348773855575) 1099511627776 := root129_rup_cert (-348773855575 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (65534880297073058218122247153670541419622937236960348666780325025827146646276336594633767818972313719261649834847354932319748096 : Nat) := by decide +kernel
  have hInt124 : (19452008240 : Int) * 65534880297073058218122247153670541419622937236960348666780325025827146646276336594633767818972313719261649834847354932319748096 ≤ (1159410232101743577615366968667867124722481853228326263597801959787212171301121814886686445662344463159545017215361233095981241 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1159410232101743577615366968667867124722481853228326263597801959787212171301121814886686445662344463159545017215361233095981241 : Int) * 1099511627776 < ((19452008240 : Int) + 1) * 65534880297073058218122247153670541419622937236960348666780325025827146646276336594633767818972313719261649834847354932319748096 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G035082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (19452008240) 1099511627776 := root129_rdn_cert (19452008240 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 : Nat) := by decide +kernel
  have hInt128 : ((19452008270 : Int) - 1) * 524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 < (9275281870640984664516247790698534789551357732265541738472983541902875447140330784768665742035102003090625879288049862642485299 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (9275281870640984664516247790698534789551357732265541738472983541902875447140330784768665742035102003090625879288049862642485299 : Int) * 1099511627776 ≤ (19452008270 : Int) * 524279042376584465744977977229364331356983497895682789334242600206617173170210692757070142551778509754093198678778839458557984768 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G035082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (19452008270) 1099511627776 := root129_rup_cert (19452008270 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 = (-23403939396074527438089100706737796955336393983203116059188603774807354310486568263004090386963228624378851009057761 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge134 : q11LiteralS005G035082FS06.c1 = q11LiteralS005G035082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-9571283978499637852446393748788604431637364285442184240037701439082504845322208444430376772011346034146145370259025423193389031048959 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 = (-9571283978499637852446393748788604431637364285442184240037701439082504845322208444430376772011346034146145370259025423193389031048959 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS06.c1) - q11LiteralS005G035082FS06.c0) = q11LiteralS005G035082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 = (953370798619249703694284434832095412133886200794333583105977826922146764416552217901791844257518247320926467650000000 : Int) * 953658022584176188947782024532651723997302720628218211157659607500349326383385583098188622082995625085628851009057761 := by decide +kernel
  have hBridge142 : q11LiteralS005G035082FS06.s1 = q11LiteralS005G035082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-48118093914700406376440350835351321470818330247931359142432452221594217410163388519474459950247148239915368373380649296416159600000000 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 = (-48118093914700406376440350835351321470818330247931359142432452221594217410163388519474459950247148239915368373380649296416159600000000 : Int) * 49060783106071718461692898581250928875633337467896297440544504715354390968163212921930585308410605747654162710465595456806610968951041 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G035082C) * q11LiteralS005G035082FS06.s1) - q11LiteralS005G035082FS06.s0) = q11LiteralS005G035082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-348773855588 : Int) * 274877906944 = (-87193463897 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G035082FS06.v.lo + (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G035082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-348773855575 : Int) * 1099511627776 = (-348773855575 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G035082FS06.v.hi + (q11LiteralS005G035082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G035082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (19452008240 : Int) * 68719476736 = (1215750515 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G035082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G035082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (19452008270 : Int) * 549755813888 = (9726004135 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G035082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G035082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G035082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
