/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G029.LiteralCoordinates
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

def q11LiteralS005G029082FS00 : FS := ⟨((1 : Rat) / 1), ((-334872927080489 : Rat) / 384872927080489), ((0 : Rat) / 1), ((189703170000000 : Rat) / 384872927080489), ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩, ⟨((0 : Rat) / 1), ((0 : Rat) / 1)⟩⟩
theorem q11LiteralS005G029082FS00_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 0 = q11LiteralS005G029082FS00 := by
  refine q11FourierSeed081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S q11LiteralS005G029082FS00 ?_
  have hBridge1 : q11LiteralS005G029082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS00.c1 = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS00.s1 = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge17 : (1 : Rat) = q11LiteralS005G029082FS00.c0 := by simpa only [hBridge12, hBridge1] using N3.eq hInt14 hInt15 hInt16
  have hInt18 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (-334872927080489 : Int) * 384872927080489 = (-334872927080489 : Int) * 384872927080489 := by decide +kernel
  have hBridge21 : q11LiteralS005G029082C = q11LiteralS005G029082FS00.c1 := by simpa only [hBridge9, hBridge2] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge25 : (0 : Rat) = q11LiteralS005G029082FS00.s0 := by simpa only [hBridge11, hBridge3] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (189703170000000 : Int) * 384872927080489 = (189703170000000 : Int) * 384872927080489 := by decide +kernel
  have hBridge29 : q11LiteralS005G029082S = q11LiteralS005G029082FS00.s1 := by simpa only [hBridge10, hBridge4] using N3.eq hInt26 hInt27 hInt28
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge33 : (0 : Rat) = q11LiteralS005G029082FS00.v.lo := by simpa only [hBridge11, hBridge5] using N3.eq hInt30 hInt31 hInt32
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge37 : (0 : Rat) = q11LiteralS005G029082FS00.v.hi := by simpa only [hBridge11, hBridge6] using N3.eq hInt34 hInt35 hInt36
  have hInt38 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge41 : (0 : Rat) = q11LiteralS005G029082FS00.d.lo := by simpa only [hBridge11, hBridge7] using N3.eq hInt38 hInt39 hInt40
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge45 : (0 : Rat) = q11LiteralS005G029082FS00.d.hi := by simpa only [hBridge11, hBridge8] using N3.eq hInt42 hInt43 hInt44
  simp only [q11FSFields081, pt]
  exact ⟨hBridge17, hBridge21, hBridge25, hBridge29, hBridge33, hBridge37, hBridge41, hBridge45⟩
def q11LiteralS005G029082FS01 : FS := ⟨((-334872927080489 : Rat) / 384872927080489), ((76152584583405603049084479121 : Rat) / 148127169999503403049084479121), ((189703170000000 : Rat) / 384872927080489), ((-127052911628695216900260000000 : Rat) / 148127169999503403049084479121), ⟨((-204837705423 : Rat) / 549755813888), ((-409675410843 : Rat) / 1099511627776)⟩, ⟨((232078253639 : Rat) / 1099511627776), ((232078253641 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G029082FS01_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 1 = q11LiteralS005G029082FS01 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 0 q11LiteralS005G029082FS00 q11LiteralS005G029082FS01
    q11LiteralS005G029082FS00_exact ?_
  have hBridge1 : q11LiteralS005G029082FS01.c0 = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS01.c1 = N3.frac (76152584583405603049084479121) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS01.s0 = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS01.s1 = N3.frac (-127052911628695216900260000000) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS01.v.lo = N3.frac (-204837705423) (549755813888) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS01.v.hi = N3.frac (-409675410843) (1099511627776) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS01.d.lo = N3.frac (232078253639) (1099511627776) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS01.d.hi = N3.frac (232078253641) (1099511627776) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((470844197227 : Rat) / 1099511627776) = N3.frac (470844197227) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 0 (pt 0)).lo = ((470844197227 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 0 (pt 0)).lo = N3.frac (470844197227) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((470844197229 : Rat) / 1099511627776) = N3.frac (470844197229) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 0 (pt 0)).hi = ((470844197229 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 0 (pt 0)).hi = N3.frac (470844197229) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS00.c0 = N3.frac (1) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS00.c1 = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS00.s0 = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS00.s1 = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS00.v.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS00.v.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS00.d.lo = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS00.d.hi = N3.frac (0) (1) := by simp only [q11LiteralS005G029082FS00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (-334872927080489 : Int) * (148127169999503403049084479121 : Int) = (224279754582909006098168958242 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS00.c1) = N3.frac (224279754582909006098168958242) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((224279754582909006098168958242 : Int) * 1 - (1 : Int) * 148127169999503403049084479121) * (148127169999503403049084479121 : Int) = (76152584583405603049084479121 : Int) * 148127169999503403049084479121 * 1 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS00.c1) - q11LiteralS005G029082FS00.c0) = N3.frac (76152584583405603049084479121) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (189703170000000 : Int) * (148127169999503403049084479121 : Int) = (-127052911628695216900260000000 : Int) * 384872927080489 * 384872927080489 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS00.s1) = N3.frac (-127052911628695216900260000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-127052911628695216900260000000 : Int) * 1 - (0 : Int) * 148127169999503403049084479121) * (148127169999503403049084479121 : Int) = (-127052911628695216900260000000 : Int) * 148127169999503403049084479121 * 1 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS00.s1) - q11LiteralS005G029082FS00.s0) = N3.frac (-127052911628695216900260000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (0 : Nat) + 1 = 1 := by decide +kernel
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (((0 : Nat) : Rat) + 1) = (1 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((0 : Nat) : Rat) + 1) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) * (189703170000000 : Int) * (384872927080489 : Int) = (189703170000000 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge66 : ((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) = N3.frac (189703170000000) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-334872927080489 : Int) * 1 < (0 : Int) * 384872927080489 := by decide +kernel
  have hBridge70 : q11LiteralS005G029082FS00.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (423172258541182211760062464 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-334872927080489 : Int) * (470844197229 : Int) * (423172258541182211760062464 : Int) = (-157672974524938297873764981 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (-157672974524938297873764981) (423172258541182211760062464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (423172258541182211760062464 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (423172258541182211760062464 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((0 : Int) * 423172258541182211760062464 + (-157672974524938297873764981 : Int) * 1) * (423172258541182211760062464 : Int) = (-157672974524938297873764981 : Int) * 1 * 423172258541182211760062464 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS00.v.lo + (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (-157672974524938297873764981) (423172258541182211760062464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (423172258541182211760062464 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-334872927080489 : Int) * (470844197227 : Int) * (423172258541182211760062464 : Int) = (-157672974524268552019604003 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (-157672974524268552019604003) (423172258541182211760062464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (423172258541182211760062464 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (423172258541182211760062464 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((0 : Int) * 423172258541182211760062464 + (-157672974524268552019604003 : Int) * 1) * (423172258541182211760062464 : Int) = (-157672974524268552019604003 : Int) * 1 * 423172258541182211760062464 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS00.v.hi + (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (-157672974524268552019604003) (423172258541182211760062464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (384872927080489 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 384872927080489 ≤ (189703170000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (3306033269852986029375488 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (189703170000000 : Int) * (470844197227 : Int) * (3306033269852986029375488 : Int) = (697817474922399293671875 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo) = N3.frac (697817474922399293671875) (3306033269852986029375488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (3306033269852986029375488 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (3306033269852986029375488 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((0 : Int) * 3306033269852986029375488 + (697817474922399293671875 : Int) * 1) * (3306033269852986029375488 : Int) = (697817474922399293671875 : Int) * 1 * 3306033269852986029375488 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo)) = N3.frac (697817474922399293671875) (3306033269852986029375488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (3306033269852986029375488 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (189703170000000 : Int) * (470844197229 : Int) * (3306033269852986029375488 : Int) = (697817474925363405703125 : Int) * 384872927080489 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi) = N3.frac (697817474925363405703125) (3306033269852986029375488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (3306033269852986029375488 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (3306033269852986029375488 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((0 : Int) * 3306033269852986029375488 + (697817474925363405703125 : Int) * 1) * (3306033269852986029375488 : Int) = (697817474925363405703125 : Int) * 1 * 3306033269852986029375488 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi)) = N3.frac (697817474925363405703125) (3306033269852986029375488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (423172258541182211760062464 : Nat) := by decide +kernel
  have hInt116 : (-409675410846 : Int) * 423172258541182211760062464 ≤ (-157672974524938297873764981 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-157672974524938297873764981 : Int) * 1099511627776 < ((-409675410846 : Int) + 1) * 423172258541182211760062464 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS00.v.lo + (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (-409675410846) 1099511627776 := root129_rdn_cert (-409675410846 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (423172258541182211760062464 : Nat) := by decide +kernel
  have hInt120 : ((-409675410843 : Int) - 1) * 423172258541182211760062464 < (-157672974524268552019604003 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-157672974524268552019604003 : Int) * 1099511627776 ≤ (-409675410843 : Int) * 423172258541182211760062464 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS00.v.hi + (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (-409675410843) 1099511627776 := root129_rup_cert (-409675410843 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (3306033269852986029375488 : Nat) := by decide +kernel
  have hInt124 : (232078253639 : Int) * 3306033269852986029375488 ≤ (697817474922399293671875 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (697817474922399293671875 : Int) * 1099511627776 < ((232078253639 : Int) + 1) * 3306033269852986029375488 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = N3.frac (232078253639) 1099511627776 := root129_rdn_cert (232078253639 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (3306033269852986029375488 : Nat) := by decide +kernel
  have hInt128 : ((232078253641 : Int) - 1) * 3306033269852986029375488 < (697817474925363405703125 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (697817474925363405703125 : Int) * 1099511627776 ≤ (232078253641 : Int) * 3306033269852986029375488 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = N3.frac (232078253641) 1099511627776 := root129_rup_cert (232078253641 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-334872927080489 : Int) * 384872927080489 = (-334872927080489 : Int) * 384872927080489 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS00.c1 = q11LiteralS005G029082FS01.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (76152584583405603049084479121 : Int) * 148127169999503403049084479121 = (76152584583405603049084479121 : Int) * 148127169999503403049084479121 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS00.c1) - q11LiteralS005G029082FS00.c0) = q11LiteralS005G029082FS01.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (189703170000000 : Int) * 384872927080489 = (189703170000000 : Int) * 384872927080489 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS00.s1 = q11LiteralS005G029082FS01.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-127052911628695216900260000000 : Int) * 148127169999503403049084479121 = (-127052911628695216900260000000 : Int) * 148127169999503403049084479121 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS00.s1) - q11LiteralS005G029082FS00.s0) = q11LiteralS005G029082FS01.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-409675410846 : Int) * 549755813888 = (-204837705423 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS00.v.lo + (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G029082FS01.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-409675410843 : Int) * 1099511627776 = (-409675410843 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS00.v.hi + (q11LiteralS005G029082FS00.c1 * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G029082FS01.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (232078253639 : Int) * 1099511627776 = (232078253639 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS00.d.lo + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).lo))) = q11LiteralS005G029082FS01.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (232078253641 : Int) * 1099511627776 = (232078253641 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS00.d.hi + (((((0 : Nat) : Rat) + 1) * q11LiteralS005G029082FS00.s1) * (q11BTab.getD 0 (pt 0)).hi))) = q11LiteralS005G029082FS01.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G029082FS02 : FS := ⟨((76152584583405603049084479121 : Rat) / 148127169999503403049084479121), ((-1399098810496209691963881953137417806970169 : Rat) / 57010137497858071064051897557587417806970169), ((-127052911628695216900260000000 : Rat) / 148127169999503403049084479121), ((56992967110365038572544973861157540710000000 : Rat) / 57010137497858071064051897557587417806970169), ⟨((-161826960515 : Rat) / 549755813888), ((-161826960513 : Rat) / 549755813888)⟩, ⟨((-54958116923 : Rat) / 1099511627776), ((-27479058459 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G029082FS02_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 2 = q11LiteralS005G029082FS02 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 1 q11LiteralS005G029082FS01 q11LiteralS005G029082FS02
    q11LiteralS005G029082FS01_exact ?_
  have hBridge1 : q11LiteralS005G029082FS02.c0 = N3.frac (76152584583405603049084479121) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS02.c1 = N3.frac (-1399098810496209691963881953137417806970169) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS02.s0 = N3.frac (-127052911628695216900260000000) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS02.s1 = N3.frac (56992967110365038572544973861157540710000000) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS02.v.lo = N3.frac (-161826960515) (549755813888) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS02.v.hi = N3.frac (-161826960513) (549755813888) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS02.d.lo = N3.frac (-54958116923) (1099511627776) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS02.d.hi = N3.frac (-27479058459) (549755813888) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((20915442193 : Rat) / 137438953472) = N3.frac (20915442193) (137438953472) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 1 (pt 0)).lo = ((20915442193 : Rat) / 137438953472) := by rfl
  have hBridge16 : (q11BTab.getD 1 (pt 0)).lo = N3.frac (20915442193) (137438953472) := hBridge15.trans hBridge14
  have hBridge17 : ((167323537545 : Rat) / 1099511627776) = N3.frac (167323537545) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 1 (pt 0)).hi = ((167323537545 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 1 (pt 0)).hi = N3.frac (167323537545) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS01.c0 = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS01.c1 = N3.frac (76152584583405603049084479121) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS01.s0 = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS01.s1 = N3.frac (-127052911628695216900260000000) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS01.v.lo = N3.frac (-204837705423) (549755813888) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS01.v.hi = N3.frac (-409675410843) (1099511627776) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS01.d.lo = N3.frac (232078253639) (1099511627776) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS01.d.hi = N3.frac (232078253641) (1099511627776) := by simp only [q11LiteralS005G029082FS01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (76152584583405603049084479121 : Int) * (57010137497858071064051897557587417806970169 : Int) = (-51002877808379110603561555554674835613940338 : Int) * 384872927080489 * 148127169999503403049084479121 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS01.c1) = N3.frac (-51002877808379110603561555554674835613940338) (57010137497858071064051897557587417806970169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-51002877808379110603561555554674835613940338 : Int) * 384872927080489 - (-334872927080489 : Int) * 57010137497858071064051897557587417806970169) * (57010137497858071064051897557587417806970169 : Int) = (-1399098810496209691963881953137417806970169 : Int) * 57010137497858071064051897557587417806970169 * 384872927080489 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS01.c1) - q11LiteralS005G029082FS01.c0) = N3.frac (-1399098810496209691963881953137417806970169) (57010137497858071064051897557587417806970169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (-127052911628695216900260000000 : Int) * (57010137497858071064051897557587417806970169 : Int) = (85093160822399732556743965148210054280000000 : Int) * 384872927080489 * 148127169999503403049084479121 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS01.s1) = N3.frac (85093160822399732556743965148210054280000000) (57010137497858071064051897557587417806970169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((85093160822399732556743965148210054280000000 : Int) * 384872927080489 - (189703170000000 : Int) * 57010137497858071064051897557587417806970169) * (57010137497858071064051897557587417806970169 : Int) = (56992967110365038572544973861157540710000000 : Int) * 57010137497858071064051897557587417806970169 * 384872927080489 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS01.s1) - q11LiteralS005G029082FS01.s0) = N3.frac (56992967110365038572544973861157540710000000) (57010137497858071064051897557587417806970169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1 : Nat) + 1 = 2 := by decide +kernel
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (((1 : Nat) : Rat) + 1) = (2 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((1 : Nat) : Rat) + 1) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2 : Int) * (-127052911628695216900260000000 : Int) * (148127169999503403049084479121 : Int) = (-254105823257390433800520000000 : Int) * 1 * 148127169999503403049084479121 := by decide +kernel
  have hBridge66 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) = N3.frac (-254105823257390433800520000000) (148127169999503403049084479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (148127169999503403049084479121 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 148127169999503403049084479121 ≤ (76152584583405603049084479121 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G029082FS01.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (20358443225500782474768784658108474458112 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (76152584583405603049084479121 : Int) * (20915442193 : Int) * (20358443225500782474768784658108474458112 : Int) = (1592764980701762877645430964628790952353 : Int) * 148127169999503403049084479121 * 137438953472 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (1592764980701762877645430964628790952353) (20358443225500782474768784658108474458112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (20358443225500782474768784658108474458112 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (81433772902003129899075138632433897832448 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-204837705423 : Int) * 20358443225500782474768784658108474458112 + (1592764980701762877645430964628790952353 : Int) * 549755813888) * (81433772902003129899075138632433897832448 : Int) = (-23970969690693869619472682685513628163771 : Int) * 549755813888 * 20358443225500782474768784658108474458112 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS01.v.lo + (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-23970969690693869619472682685513628163771) (81433772902003129899075138632433897832448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (162867545804006259798150277264867795664896 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (76152584583405603049084479121 : Int) * (167323537545 : Int) * (162867545804006259798150277264867795664896 : Int) = (12742119845690255605746853320079412097945 : Int) * 148127169999503403049084479121 * 1099511627776 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (12742119845690255605746853320079412097945) (162867545804006259798150277264867795664896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (162867545804006259798150277264867795664896 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (81433772902003129899075138632433897832448 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-409675410843 : Int) * 162867545804006259798150277264867795664896 + (12742119845690255605746853320079412097945 : Int) * 1099511627776) * (81433772902003129899075138632433897832448 : Int) = (-23970969690433602572181724779415459205529 : Int) * 1099511627776 * 162867545804006259798150277264867795664896 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS01.v.hi + (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-23970969690433602572181724779415459205529) (81433772902003129899075138632433897832448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (148127169999503403049084479121 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-254105823257390433800520000000 : Int) * 1 < (0 : Int) * 148127169999503403049084479121 := by decide +kernel
  have hBridge94 : ((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (318100675398449726168262260282944913408 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-254105823257390433800520000000 : Int) * (167323537545 : Int) * (318100675398449726168262260282944913408 : Int) = (-83042744644943559470205361836959765625 : Int) * 148127169999503403049084479121 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi) = N3.frac (-83042744644943559470205361836959765625) (318100675398449726168262260282944913408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (318100675398449726168262260282944913408 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (162867545804006259798150277264867795664896 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((232078253639 : Int) * 318100675398449726168262260282944913408 + (-83042744644943559470205361836959765625 : Int) * 1099511627776) * (162867545804006259798150277264867795664896 : Int) = (-8140790328239080171876071548341762228681 : Int) * 1099511627776 * 318100675398449726168262260282944913408 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi)) = N3.frac (-8140790328239080171876071548341762228681) (162867545804006259798150277264867795664896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (39762584424806215771032782535368114176 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-254105823257390433800520000000 : Int) * (20915442193 : Int) * (39762584424806215771032782535368114176 : Int) = (-10380343080555907379269471393242890625 : Int) * 148127169999503403049084479121 * 137438953472 := by decide +kernel
  have hBridge109 : (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo) = N3.frac (-10380343080555907379269471393242890625) (39762584424806215771032782535368114176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (39762584424806215771032782535368114176 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (162867545804006259798150277264867795664896 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((232078253641 : Int) * 39762584424806215771032782535368114176 + (-10380343080555907379269471393242890625 : Int) * 1099511627776) * (162867545804006259798150277264867795664896 : Int) = (-8140790327688720008619674308443073270439 : Int) * 1099511627776 * 39762584424806215771032782535368114176 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo)) = N3.frac (-8140790327688720008619674308443073270439) (162867545804006259798150277264867795664896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (81433772902003129899075138632433897832448 : Nat) := by decide +kernel
  have hInt116 : (-323653921030 : Int) * 81433772902003129899075138632433897832448 ≤ (-23970969690693869619472682685513628163771 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-23970969690693869619472682685513628163771 : Int) * 1099511627776 < ((-323653921030 : Int) + 1) * 81433772902003129899075138632433897832448 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS01.v.lo + (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-323653921030) 1099511627776 := root129_rdn_cert (-323653921030 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (81433772902003129899075138632433897832448 : Nat) := by decide +kernel
  have hInt120 : ((-323653921026 : Int) - 1) * 81433772902003129899075138632433897832448 < (-23970969690433602572181724779415459205529 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-23970969690433602572181724779415459205529 : Int) * 1099511627776 ≤ (-323653921026 : Int) * 81433772902003129899075138632433897832448 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS01.v.hi + (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-323653921026) 1099511627776 := root129_rup_cert (-323653921026 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (162867545804006259798150277264867795664896 : Nat) := by decide +kernel
  have hInt124 : (-54958116923 : Int) * 162867545804006259798150277264867795664896 ≤ (-8140790328239080171876071548341762228681 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (-8140790328239080171876071548341762228681 : Int) * 1099511627776 < ((-54958116923 : Int) + 1) * 162867545804006259798150277264867795664896 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = N3.frac (-54958116923) 1099511627776 := root129_rdn_cert (-54958116923 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (162867545804006259798150277264867795664896 : Nat) := by decide +kernel
  have hInt128 : ((-54958116918 : Int) - 1) * 162867545804006259798150277264867795664896 < (-8140790327688720008619674308443073270439 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (-8140790327688720008619674308443073270439 : Int) * 1099511627776 ≤ (-54958116918 : Int) * 162867545804006259798150277264867795664896 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = N3.frac (-54958116918) 1099511627776 := root129_rup_cert (-54958116918 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (76152584583405603049084479121 : Int) * 148127169999503403049084479121 = (76152584583405603049084479121 : Int) * 148127169999503403049084479121 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS01.c1 = q11LiteralS005G029082FS02.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-1399098810496209691963881953137417806970169 : Int) * 57010137497858071064051897557587417806970169 = (-1399098810496209691963881953137417806970169 : Int) * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS01.c1) - q11LiteralS005G029082FS01.c0) = q11LiteralS005G029082FS02.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-127052911628695216900260000000 : Int) * 148127169999503403049084479121 = (-127052911628695216900260000000 : Int) * 148127169999503403049084479121 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS01.s1 = q11LiteralS005G029082FS02.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (56992967110365038572544973861157540710000000 : Int) * 57010137497858071064051897557587417806970169 = (56992967110365038572544973861157540710000000 : Int) * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS01.s1) - q11LiteralS005G029082FS01.s0) = q11LiteralS005G029082FS02.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-323653921030 : Int) * 549755813888 = (-161826960515 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS01.v.lo + (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G029082FS02.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-323653921026 : Int) * 549755813888 = (-161826960513 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS01.v.hi + (q11LiteralS005G029082FS01.c1 * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G029082FS02.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-54958116923 : Int) * 1099511627776 = (-54958116923 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS01.d.lo + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).hi))) = q11LiteralS005G029082FS02.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (-54958116918 : Int) * 549755813888 = (-27479058459 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS01.d.hi + (((((1 : Nat) : Rat) + 1) * q11LiteralS005G029082FS01.s1) * (q11BTab.getD 1 (pt 0)).lo))) = q11LiteralS005G029082FS02.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G029082FS03 : FS := ⟨((-1399098810496209691963881953137417806970169 : Rat) / 57010137497858071064051897557587417806970169), ((-10343226214596291548272313559202640513322951583420115067359 : Rat) / 21941658492061780998060756574767293732253183616579884932641), ((56992967110365038572544973861157540710000000 : Rat) / 57010137497858071064051897557587417806970169), ((-19350815198744339686552480757705849270386756618942920000000 : Rat) / 21941658492061780998060756574767293732253183616579884932641), ⟨((-325237963947 : Rat) / 1099511627776), ((-162618981971 : Rat) / 549755813888)⟩, ⟨((138622147359 : Rat) / 1099511627776), ((17327768421 : Rat) / 137438953472)⟩⟩
theorem q11LiteralS005G029082FS03_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 3 = q11LiteralS005G029082FS03 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 2 q11LiteralS005G029082FS02 q11LiteralS005G029082FS03
    q11LiteralS005G029082FS02_exact ?_
  have hBridge1 : q11LiteralS005G029082FS03.c0 = N3.frac (-1399098810496209691963881953137417806970169) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS03.c1 = N3.frac (-10343226214596291548272313559202640513322951583420115067359) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS03.s0 = N3.frac (56992967110365038572544973861157540710000000) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS03.s1 = N3.frac (-19350815198744339686552480757705849270386756618942920000000) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS03.v.lo = N3.frac (-325237963947) (1099511627776) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS03.v.hi = N3.frac (-162618981971) (549755813888) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS03.d.lo = N3.frac (138622147359) (1099511627776) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS03.d.hi = N3.frac (17327768421) (137438953472) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((16136548717 : Rat) / 274877906944) = N3.frac (16136548717) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 2 (pt 0)).lo = ((16136548717 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 2 (pt 0)).lo = N3.frac (16136548717) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((64546194869 : Rat) / 1099511627776) = N3.frac (64546194869) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 2 (pt 0)).hi = ((64546194869 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 2 (pt 0)).hi = N3.frac (64546194869) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS02.c0 = N3.frac (76152584583405603049084479121) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS02.c1 = N3.frac (-1399098810496209691963881953137417806970169) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS02.s0 = N3.frac (-127052911628695216900260000000) (148127169999503403049084479121) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS02.s1 = N3.frac (56992967110365038572544973861157540710000000) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS02.v.lo = N3.frac (-161826960515) (549755813888) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS02.v.hi = N3.frac (-161826960513) (549755813888) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS02.d.lo = N3.frac (-54958116923) (1099511627776) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS02.d.hi = N3.frac (-27479058459) (549755813888) := by simp only [q11LiteralS005G029082FS02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (-1399098810496209691963881953137417806970169 : Int) * (21941658492061780998060756574767293732253183616579884932641 : Int) = (937040627891392252223485899652169657536198233159769865282 : Int) * 384872927080489 * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS02.c1) = N3.frac (937040627891392252223485899652169657536198233159769865282) (21941658492061780998060756574767293732253183616579884932641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((937040627891392252223485899652169657536198233159769865282 : Int) * 148127169999503403049084479121 - (76152584583405603049084479121 : Int) * 21941658492061780998060756574767293732253183616579884932641) * (21941658492061780998060756574767293732253183616579884932641 : Int) = (-10343226214596291548272313559202640513322951583420115067359 : Int) * 21941658492061780998060756574767293732253183616579884932641 * 148127169999503403049084479121 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS02.c1) - q11LiteralS005G029082FS02.c0) = N3.frac (-10343226214596291548272313559202640513322951583420115067359) (21941658492061780998060756574767293732253183616579884932641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (56992967110365038572544973861157540710000000 : Int) * (21941658492061780998060756574767293732253183616579884932641 : Int) = (-38170803438499958870004417651379779333580134928414380000000 : Int) * 384872927080489 * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS02.s1) = N3.frac (-38170803438499958870004417651379779333580134928414380000000) (21941658492061780998060756574767293732253183616579884932641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (148127169999503403049084479121 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-38170803438499958870004417651379779333580134928414380000000 : Int) * 148127169999503403049084479121 - (-127052911628695216900260000000 : Int) * 21941658492061780998060756574767293732253183616579884932641) * (21941658492061780998060756574767293732253183616579884932641 : Int) = (-19350815198744339686552480757705849270386756618942920000000 : Int) * 21941658492061780998060756574767293732253183616579884932641 * 148127169999503403049084479121 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS02.s1) - q11LiteralS005G029082FS02.s0) = N3.frac (-19350815198744339686552480757705849270386756618942920000000) (21941658492061780998060756574767293732253183616579884932641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2 : Nat) + 1 = 3 := by decide +kernel
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (((2 : Nat) : Rat) + 1) = (3 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((2 : Nat) : Rat) + 1) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3 : Int) * (56992967110365038572544973861157540710000000 : Int) * (57010137497858071064051897557587417806970169 : Int) = (170978901331095115717634921583472622130000000 : Int) * 1 * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge66 : ((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) = N3.frac (170978901331095115717634921583472622130000000) (57010137497858071064051897557587417806970169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (57010137497858071064051897557587417806970169 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-1399098810496209691963881953137417806970169 : Int) * 1 < (0 : Int) * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge70 : q11LiteralS005G029082FS02.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (62683309080003503429055186241684540452358378675863814144 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-1399098810496209691963881953137417806970169 : Int) * (64546194869 : Int) * (62683309080003503429055186241684540452358378675863814144 : Int) = (-90306504463274453363387187856920095704167154743862861 : Int) * 57010137497858071064051897557587417806970169 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (-90306504463274453363387187856920095704167154743862861) (62683309080003503429055186241684540452358378675863814144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (62683309080003503429055186241684540452358378675863814144 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (62683309080003503429055186241684540452358378675863814144 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-161826960515 : Int) * 62683309080003503429055186241684540452358378675863814144 + (-90306504463274453363387187856920095704167154743862861 : Int) * 549755813888) * (62683309080003503429055186241684540452358378675863814144 : Int) = (-18541861044104472379676168111781968095922906015835616931 : Int) * 549755813888 * 62683309080003503429055186241684540452358378675863814144 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS02.v.lo + (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (-18541861044104472379676168111781968095922906015835616931) (62683309080003503429055186241684540452358378675863814144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (15670827270000875857263796560421135113089594668965953536 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-1399098810496209691963881953137417806970169 : Int) * (16136548717 : Int) * (15670827270000875857263796560421135113089594668965953536 : Int) = (-22576626115468838638222744541239053437757434234223173 : Int) * 57010137497858071064051897557587417806970169 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (-22576626115468838638222744541239053437757434234223173) (15670827270000875857263796560421135113089594668965953536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (15670827270000875857263796560421135113089594668965953536 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (31341654540001751714527593120842270226179189337931907072 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-161826960513 : Int) * 15670827270000875857263796560421135113089594668965953536 + (-22576626115468838638222744541239053437757434234223173 : Int) * 549755813888) * (31341654540001751714527593120842270226179189337931907072 : Int) = (-9270930521937516365437119808916898311869709463400383043 : Int) * 549755813888 * 15670827270000875857263796560421135113089594668965953536 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS02.v.hi + (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (-9270930521937516365437119808916898311869709463400383043) (31341654540001751714527593120842270226179189337931907072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (57010137497858071064051897557587417806970169 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 57010137497858071064051897557587417806970169 ≤ (170978901331095115717634921583472622130000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (122428338046881842634873410628290118071012458351296512 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (170978901331095115717634921583472622130000000 : Int) * (16136548717 : Int) * (122428338046881842634873410628290118071012458351296512 : Int) = (21554760710221503763581002563688912101847478962578125 : Int) * 57010137497858071064051897557587417806970169 * 274877906944 := by decide +kernel
  have hBridge99 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo) = N3.frac (21554760710221503763581002563688912101847478962578125) (122428338046881842634873410628290118071012458351296512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (122428338046881842634873410628290118071012458351296512 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (62683309080003503429055186241684540452358378675863814144 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((-54958116923 : Int) * 122428338046881842634873410628290118071012458351296512 + (21554760710221503763581002563688912101847478962578125 : Int) * 1099511627776) * (62683309080003503429055186241684540452358378675863814144 : Int) = (7902867681229819395356066104498815562516790436564930013 : Int) * 1099511627776 * 122428338046881842634873410628290118071012458351296512 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo)) = N3.frac (7902867681229819395356066104498815562516790436564930013) (62683309080003503429055186241684540452358378675863814144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (489713352187527370539493642513160472284049833405186048 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (170978901331095115717634921583472622130000000 : Int) * (64546194869 : Int) * (489713352187527370539493642513160472284049833405186048 : Int) = (86219042842221787720973190846299671232260795710703125 : Int) * 57010137497858071064051897557587417806970169 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi) = N3.frac (86219042842221787720973190846299671232260795710703125) (489713352187527370539493642513160472284049833405186048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (489713352187527370539493642513160472284049833405186048 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (31341654540001751714527593120842270226179189337931907072 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((-27479058459 : Int) * 489713352187527370539493642513160472284049833405186048 + (86219042842221787720973190846299671232260795710703125 : Int) * 549755813888) * (31341654540001751714527593120842270226179189337931907072 : Int) = (3951433840842924492088225787768354985944100073864890429 : Int) * 549755813888 * 489713352187527370539493642513160472284049833405186048 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi)) = N3.frac (3951433840842924492088225787768354985944100073864890429) (31341654540001751714527593120842270226179189337931907072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (62683309080003503429055186241684540452358378675863814144 : Nat) := by decide +kernel
  have hInt116 : (-325237963947 : Int) * 62683309080003503429055186241684540452358378675863814144 ≤ (-18541861044104472379676168111781968095922906015835616931 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-18541861044104472379676168111781968095922906015835616931 : Int) * 1099511627776 < ((-325237963947 : Int) + 1) * 62683309080003503429055186241684540452358378675863814144 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS02.v.lo + (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (-325237963947) 1099511627776 := root129_rdn_cert (-325237963947 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (31341654540001751714527593120842270226179189337931907072 : Nat) := by decide +kernel
  have hInt120 : ((-325237963942 : Int) - 1) * 31341654540001751714527593120842270226179189337931907072 < (-9270930521937516365437119808916898311869709463400383043 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-9270930521937516365437119808916898311869709463400383043 : Int) * 1099511627776 ≤ (-325237963942 : Int) * 31341654540001751714527593120842270226179189337931907072 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS02.v.hi + (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (-325237963942) 1099511627776 := root129_rup_cert (-325237963942 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (62683309080003503429055186241684540452358378675863814144 : Nat) := by decide +kernel
  have hInt124 : (138622147359 : Int) * 62683309080003503429055186241684540452358378675863814144 ≤ (7902867681229819395356066104498815562516790436564930013 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (7902867681229819395356066104498815562516790436564930013 : Int) * 1099511627776 < ((138622147359 : Int) + 1) * 62683309080003503429055186241684540452358378675863814144 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = N3.frac (138622147359) 1099511627776 := root129_rdn_cert (138622147359 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (31341654540001751714527593120842270226179189337931907072 : Nat) := by decide +kernel
  have hInt128 : ((138622147368 : Int) - 1) * 31341654540001751714527593120842270226179189337931907072 < (3951433840842924492088225787768354985944100073864890429 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (3951433840842924492088225787768354985944100073864890429 : Int) * 1099511627776 ≤ (138622147368 : Int) * 31341654540001751714527593120842270226179189337931907072 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = N3.frac (138622147368) 1099511627776 := root129_rup_cert (138622147368 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-1399098810496209691963881953137417806970169 : Int) * 57010137497858071064051897557587417806970169 = (-1399098810496209691963881953137417806970169 : Int) * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS02.c1 = q11LiteralS005G029082FS03.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-10343226214596291548272313559202640513322951583420115067359 : Int) * 21941658492061780998060756574767293732253183616579884932641 = (-10343226214596291548272313559202640513322951583420115067359 : Int) * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS02.c1) - q11LiteralS005G029082FS02.c0) = q11LiteralS005G029082FS03.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (56992967110365038572544973861157540710000000 : Int) * 57010137497858071064051897557587417806970169 = (56992967110365038572544973861157540710000000 : Int) * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS02.s1 = q11LiteralS005G029082FS03.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-19350815198744339686552480757705849270386756618942920000000 : Int) * 21941658492061780998060756574767293732253183616579884932641 = (-19350815198744339686552480757705849270386756618942920000000 : Int) * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS02.s1) - q11LiteralS005G029082FS02.s0) = q11LiteralS005G029082FS03.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-325237963947 : Int) * 1099511627776 = (-325237963947 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS02.v.lo + (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G029082FS03.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-325237963942 : Int) * 549755813888 = (-162618981971 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS02.v.hi + (q11LiteralS005G029082FS02.c1 * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G029082FS03.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (138622147359 : Int) * 1099511627776 = (138622147359 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS02.d.lo + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).lo))) = q11LiteralS005G029082FS03.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (138622147368 : Int) * 137438953472 = (17327768421 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS02.d.hi + (((((2 : Nat) : Rat) + 1) * q11LiteralS005G029082FS02.s1) * (q11BTab.getD 2 (pt 0)).hi))) = q11LiteralS005G029082FS03.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G029082FS04 : FS := ⟨((-10343226214596291548272313559202640513322951583420115067359 : Rat) / 21941658492061780998060756574767293732253183616579884932641), ((7134577423223487466997764316161667795026455481927983626337612131449658551 : Rat) / 8444750328840286067924185397518094918547481788796872539463637868550341449), ((-19350815198744339686552480757705849270386756618942920000000 : Rat) / 21941658492061780998060756574767293732253183616579884932641), ((4517921326061114743098359022060334596154422563814883649786170859850000000 : Rat) / 8444750328840286067924185397518094918547481788796872539463637868550341449), ⟨((-333040501013 : Rat) / 1099511627776), ((-166520250503 : Rat) / 549755813888)⟩, ⟨((10029008357 : Rat) / 137438953472), ((40116033435 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G029082FS04_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 4 = q11LiteralS005G029082FS04 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 3 q11LiteralS005G029082FS03 q11LiteralS005G029082FS04
    q11LiteralS005G029082FS03_exact ?_
  have hBridge1 : q11LiteralS005G029082FS04.c0 = N3.frac (-10343226214596291548272313559202640513322951583420115067359) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS04.c1 = N3.frac (7134577423223487466997764316161667795026455481927983626337612131449658551) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS04.s0 = N3.frac (-19350815198744339686552480757705849270386756618942920000000) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS04.s1 = N3.frac (4517921326061114743098359022060334596154422563814883649786170859850000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS04.v.lo = N3.frac (-333040501013) (1099511627776) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS04.v.hi = N3.frac (-166520250503) (549755813888) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS04.d.lo = N3.frac (10029008357) (137438953472) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS04.d.hi = N3.frac (40116033435) (549755813888) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((4137988479 : Rat) / 274877906944) = N3.frac (4137988479) (274877906944) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 3 (pt 0)).lo = ((4137988479 : Rat) / 274877906944) := by rfl
  have hBridge16 : (q11BTab.getD 3 (pt 0)).lo = N3.frac (4137988479) (274877906944) := hBridge15.trans hBridge14
  have hBridge17 : ((16551953917 : Rat) / 1099511627776) = N3.frac (16551953917) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 3 (pt 0)).hi = ((16551953917 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 3 (pt 0)).hi = N3.frac (16551953917) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS03.c0 = N3.frac (-1399098810496209691963881953137417806970169) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS03.c1 = N3.frac (-10343226214596291548272313559202640513322951583420115067359) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS03.s0 = N3.frac (56992967110365038572544973861157540710000000) (57010137497858071064051897557587417806970169) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS03.s1 = N3.frac (-19350815198744339686552480757705849270386756618942920000000) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS03.v.lo = N3.frac (-325237963947) (1099511627776) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS03.v.hi = N3.frac (-162618981971) (549755813888) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS03.d.lo = N3.frac (138622147359) (1099511627776) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS03.d.hi = N3.frac (17327768421) (137438953472) := by simp only [q11LiteralS005G029082FS03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (-10343226214596291548272313559202640513322951583420115067359 : Int) * (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) = (6927332875875012417803904690121732521783801250592059306562424262899317102 : Int) * 384872927080489 * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS03.c1) = N3.frac (6927332875875012417803904690121732521783801250592059306562424262899317102) (8444750328840286067924185397518094918547481788796872539463637868550341449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((6927332875875012417803904690121732521783801250592059306562424262899317102 : Int) * 57010137497858071064051897557587417806970169 - (-1399098810496209691963881953137417806970169 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449) * (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) = (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS03.c1) - q11LiteralS005G029082FS03.c0) = N3.frac (7134577423223487466997764316161667795026455481927983626337612131449658551) (8444750328840286067924185397518094918547481788796872539463637868550341449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (-19350815198744339686552480757705849270386756618942920000000 : Int) * (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) = (12960128253994263040099649854950116347804427425892397839657873375760000000 : Int) * 384872927080489 * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS03.s1) = N3.frac (12960128253994263040099649854950116347804427425892397839657873375760000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (57010137497858071064051897557587417806970169 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((12960128253994263040099649854950116347804427425892397839657873375760000000 : Int) * 57010137497858071064051897557587417806970169 - (56992967110365038572544973861157540710000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449) * (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) = (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 * 57010137497858071064051897557587417806970169 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS03.s1) - q11LiteralS005G029082FS03.s0) = N3.frac (4517921326061114743098359022060334596154422563814883649786170859850000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (3 : Nat) + 1 = 4 := by decide +kernel
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (((3 : Nat) : Rat) + 1) = (4 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((3 : Nat) : Rat) + 1) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4 : Int) * (-19350815198744339686552480757705849270386756618942920000000 : Int) * (21941658492061780998060756574767293732253183616579884932641 : Int) = (-77403260794977358746209923030823397081547026475771680000000 : Int) * 1 * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge66 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) = N3.frac (-77403260794977358746209923030823397081547026475771680000000) (21941658492061780998060756574767293732253183616579884932641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (21941658492061780998060756574767293732253183616579884932641 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-10343226214596291548272313559202640513322951583420115067359 : Int) * 1 < (0 : Int) * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge70 : q11LiteralS005G029082FS03.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (24125108644711942399535408360868481379956020230423963944226882024636416 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-10343226214596291548272313559202640513322951583420115067359 : Int) * (16551953917 : Int) * (24125108644711942399535408360868481379956020230423963944226882024636416 : Int) = (-171200603657104170466099914998896357041238719147191925845763518895203 : Int) * 21941658492061780998060756574767293732253183616579884932641 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-171200603657104170466099914998896357041238719147191925845763518895203) (24125108644711942399535408360868481379956020230423963944226882024636416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (24125108644711942399535408360868481379956020230423963944226882024636416 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (12062554322355971199767704180434240689978010115211981972113441012318208 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-325237963947 : Int) * 24125108644711942399535408360868481379956020230423963944226882024636416 + (-171200603657104170466099914998896357041238719147191925845763518895203 : Int) * 1099511627776) * (12062554322355971199767704180434240689978010115211981972113441012318208 : Int) = (-3653730468617840042204996969389302322923279361656185806506732800194615 : Int) * 1099511627776 * 24125108644711942399535408360868481379956020230423963944226882024636416 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS03.v.lo + (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (-3653730468617840042204996969389302322923279361656185806506732800194615) (12062554322355971199767704180434240689978010115211981972113441012318208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (6031277161177985599883852090217120344989005057605990986056720506159104 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-10343226214596291548272313559202640513322951583420115067359 : Int) * (4137988479 : Int) * (6031277161177985599883852090217120344989005057605990986056720506159104 : Int) = (-42800150911690236062875905862656010870509019658467243565585850956961 : Int) * 21941658492061780998060756574767293732253183616579884932641 * 274877906944 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-42800150911690236062875905862656010870509019658467243565585850956961) (6031277161177985599883852090217120344989005057605990986056720506159104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (6031277161177985599883852090217120344989005057605990986056720506159104 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (12062554322355971199767704180434240689978010115211981972113441012318208 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-162618981971 : Int) * 6031277161177985599883852090217120344989005057605990986056720506159104 + (-42800150911690236062875905862656010870509019658467243565585850956961 : Int) * 549755813888) * (12062554322355971199767704180434240689978010115211981972113441012318208 : Int) = (-3653730468557814282867544371120014274706759807068891371673573030329333 : Int) * 549755813888 * 6031277161177985599883852090217120344989005057605990986056720506159104 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS03.v.hi + (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (-3653730468557814282867544371120014274706759807068891371673573030329333) (12062554322355971199767704180434240689978010115211981972113441012318208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (21941658492061780998060756574767293732253183616579884932641 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-77403260794977358746209923030823397081547026475771680000000 : Int) * 1 < (0 : Int) * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge94 : ((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (11779838205425753124773148613705313173806650503136701144642032238592 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-77403260794977358746209923030823397081547026475771680000000 : Int) * (16551953917 : Int) * (11779838205425753124773148613705313173806650503136701144642032238592 : Int) = (-625573830910155286633615011921047772978104820944995978698081328125 : Int) * 21941658492061780998060756574767293732253183616579884932641 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi) = N3.frac (-625573830910155286633615011921047772978104820944995978698081328125) (11779838205425753124773148613705313173806650503136701144642032238592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (11779838205425753124773148613705313173806650503136701144642032238592 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (24125108644711942399535408360868481379956020230423963944226882024636416 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((138622147359 : Int) * 11779838205425753124773148613705313173806650503136701144642032238592 + (-625573830910155286633615011921047772978104820944995978698081328125 : Int) * 1099511627776) * (24125108644711942399535408360868481379956020230423963944226882024636416 : Int) = (1760424611083443910219520746728114053826879237099069600354153931045119 : Int) * 1099511627776 * 11779838205425753124773148613705313173806650503136701144642032238592 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi)) = N3.frac (1760424611083443910219520746728114053826879237099069600354153931045119) (24125108644711942399535408360868481379956020230423963944226882024636416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (2944959551356438281193287153426328293451662625784175286160508059648 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-77403260794977358746209923030823397081547026475771680000000 : Int) * (4137988479 : Int) * (2944959551356438281193287153426328293451662625784175286160508059648 : Int) = (-156393457718090181424641868367687489749552646022192961169177109375 : Int) * 21941658492061780998060756574767293732253183616579884932641 * 274877906944 := by decide +kernel
  have hBridge109 : (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo) = N3.frac (-156393457718090181424641868367687489749552646022192961169177109375) (2944959551356438281193287153426328293451662625784175286160508059648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (2944959551356438281193287153426328293451662625784175286160508059648 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (3015638580588992799941926045108560172494502528802995493028360253079552 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((17327768421 : Int) * 2944959551356438281193287153426328293451662625784175286160508059648 + (-156393457718090181424641868367687489749552646022192961169177109375 : Int) * 137438953472) * (3015638580588992799941926045108560172494502528802995493028360253079552 : Int) = (220053076419790262180381766807108848253826034721361909922393071929861 : Int) * 137438953472 * 2944959551356438281193287153426328293451662625784175286160508059648 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo)) = N3.frac (220053076419790262180381766807108848253826034721361909922393071929861) (3015638580588992799941926045108560172494502528802995493028360253079552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (12062554322355971199767704180434240689978010115211981972113441012318208 : Nat) := by decide +kernel
  have hInt116 : (-333040501013 : Int) * 12062554322355971199767704180434240689978010115211981972113441012318208 ≤ (-3653730468617840042204996969389302322923279361656185806506732800194615 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-3653730468617840042204996969389302322923279361656185806506732800194615 : Int) * 1099511627776 < ((-333040501013 : Int) + 1) * 12062554322355971199767704180434240689978010115211981972113441012318208 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS03.v.lo + (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (-333040501013) 1099511627776 := root129_rdn_cert (-333040501013 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (12062554322355971199767704180434240689978010115211981972113441012318208 : Nat) := by decide +kernel
  have hInt120 : ((-333040501006 : Int) - 1) * 12062554322355971199767704180434240689978010115211981972113441012318208 < (-3653730468557814282867544371120014274706759807068891371673573030329333 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-3653730468557814282867544371120014274706759807068891371673573030329333 : Int) * 1099511627776 ≤ (-333040501006 : Int) * 12062554322355971199767704180434240689978010115211981972113441012318208 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS03.v.hi + (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (-333040501006) 1099511627776 := root129_rup_cert (-333040501006 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (24125108644711942399535408360868481379956020230423963944226882024636416 : Nat) := by decide +kernel
  have hInt124 : (80232066856 : Int) * 24125108644711942399535408360868481379956020230423963944226882024636416 ≤ (1760424611083443910219520746728114053826879237099069600354153931045119 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (1760424611083443910219520746728114053826879237099069600354153931045119 : Int) * 1099511627776 < ((80232066856 : Int) + 1) * 24125108644711942399535408360868481379956020230423963944226882024636416 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = N3.frac (80232066856) 1099511627776 := root129_rdn_cert (80232066856 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (3015638580588992799941926045108560172494502528802995493028360253079552 : Nat) := by decide +kernel
  have hInt128 : ((80232066870 : Int) - 1) * 3015638580588992799941926045108560172494502528802995493028360253079552 < (220053076419790262180381766807108848253826034721361909922393071929861 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (220053076419790262180381766807108848253826034721361909922393071929861 : Int) * 1099511627776 ≤ (80232066870 : Int) * 3015638580588992799941926045108560172494502528802995493028360253079552 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = N3.frac (80232066870) 1099511627776 := root129_rup_cert (80232066870 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-10343226214596291548272313559202640513322951583420115067359 : Int) * 21941658492061780998060756574767293732253183616579884932641 = (-10343226214596291548272313559202640513322951583420115067359 : Int) * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS03.c1 = q11LiteralS005G029082FS04.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 = (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS03.c1) - q11LiteralS005G029082FS03.c0) = q11LiteralS005G029082FS04.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-19350815198744339686552480757705849270386756618942920000000 : Int) * 21941658492061780998060756574767293732253183616579884932641 = (-19350815198744339686552480757705849270386756618942920000000 : Int) * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS03.s1 = q11LiteralS005G029082FS04.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 = (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS03.s1) - q11LiteralS005G029082FS03.s0) = q11LiteralS005G029082FS04.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-333040501013 : Int) * 1099511627776 = (-333040501013 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS03.v.lo + (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G029082FS04.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-333040501006 : Int) * 549755813888 = (-166520250503 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS03.v.hi + (q11LiteralS005G029082FS03.c1 * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G029082FS04.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (80232066856 : Int) * 137438953472 = (10029008357 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS03.d.lo + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).hi))) = q11LiteralS005G029082FS04.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (80232066870 : Int) * 549755813888 = (40116033435 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS03.d.hi + (((((3 : Nat) : Rat) + 1) * q11LiteralS005G029082FS03.s1) * (q11BTab.getD 3 (pt 0)).lo))) = q11LiteralS005G029082FS04.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G029082FS05 : FS := ⟨((7134577423223487466997764316161667795026455481927983626337612131449658551 : Rat) / 8444750328840286067924185397518094918547481788796872539463637868550341449), ((-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Rat) / 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561), ((4517921326061114743098359022060334596154422563814883649786170859850000000 : Rat) / 8444750328840286067924185397518094918547481788796872539463637868550341449), ((-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Rat) / 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561), ⟨((-84060729237 : Rat) / 274877906944), ((-336242916939 : Rat) / 1099511627776)⟩, ⟨((35046264615 : Rat) / 549755813888), ((70092529247 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G029082FS05_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 5 = q11LiteralS005G029082FS05 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 4 q11LiteralS005G029082FS04 q11LiteralS005G029082FS05
    q11LiteralS005G029082FS04_exact ?_
  have hBridge1 : q11LiteralS005G029082FS05.c0 = N3.frac (7134577423223487466997764316161667795026455481927983626337612131449658551) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS05.c1 = N3.frac (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS05.s0 = N3.frac (4517921326061114743098359022060334596154422563814883649786170859850000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS05.s1 = N3.frac (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS05.v.lo = N3.frac (-84060729237) (274877906944) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS05.v.hi = N3.frac (-336242916939) (1099511627776) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS05.d.lo = N3.frac (35046264615) (549755813888) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS05.d.hi = N3.frac (70092529247) (1099511627776) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-3790498219 : Rat) / 1099511627776) = N3.frac (-3790498219) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 4 (pt 0)).lo = ((-3790498219 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 4 (pt 0)).lo = N3.frac (-3790498219) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-1895249109 : Rat) / 549755813888) = N3.frac (-1895249109) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 4 (pt 0)).hi = ((-1895249109 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 4 (pt 0)).hi = N3.frac (-1895249109) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS04.c0 = N3.frac (-10343226214596291548272313559202640513322951583420115067359) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS04.c1 = N3.frac (7134577423223487466997764316161667795026455481927983626337612131449658551) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS04.s0 = N3.frac (-19350815198744339686552480757705849270386756618942920000000) (21941658492061780998060756574767293732253183616579884932641) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS04.s1 = N3.frac (4517921326061114743098359022060334596154422563814883649786170859850000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS04.v.lo = N3.frac (-333040501013) (1099511627776) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS04.v.hi = N3.frac (-166520250503) (549755813888) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS04.d.lo = N3.frac (10029008357) (137438953472) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS04.d.hi = N3.frac (40116033435) (549755813888) := by simp only [q11LiteralS005G029082FS04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) = (-4778353650394444050878385043480788303531363337644607710889303877499087949944400688222878 : Int) * 384872927080489 * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS04.c1) = N3.frac (-4778353650394444050878385043480788303531363337644607710889303877499087949944400688222878) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-4778353650394444050878385043480788303531363337644607710889303877499087949944400688222878 : Int) * 21941658492061780998060756574767293732253183616579884932641 - (-10343226214596291548272313559202640513322951583420115067359 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) * (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) = (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS04.c1) - q11LiteralS005G029082FS04.c0) = N3.frac (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) = (-3025859077554899689035067198342891272280417398498815383414468260095430774576933300000000 : Int) * 384872927080489 * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS04.s1) = N3.frac (-3025859077554899689035067198342891272280417398498815383414468260095430774576933300000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (21941658492061780998060756574767293732253183616579884932641 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3025859077554899689035067198342891272280417398498815383414468260095430774576933300000000 : Int) * 21941658492061780998060756574767293732253183616579884932641 - (-19350815198744339686552480757705849270386756618942920000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) * (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) = (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 * 21941658492061780998060756574767293732253183616579884932641 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS04.s1) - q11LiteralS005G029082FS04.s0) = N3.frac (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4 : Nat) + 1 = 5 := by decide +kernel
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (((4 : Nat) : Rat) + 1) = (5 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((4 : Nat) : Rat) + 1) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5 : Int) * (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) = (22589606630305573715491795110301672980772112819074418248930854299250000000 : Int) * 1 * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge66 : ((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) = N3.frac (22589606630305573715491795110301672980772112819074418248930854299250000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 ≤ (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G029082FS04.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (9285101180225094212868815587783930174306615835145765566483659270812381043990592487424 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * (-3790498219 : Int) * (9285101180225094212868815587783930174306615835145765566483659270812381043990592487424 : Int) = (-27043603016046238482623846917392554693117436562130808621893880276972724625723620669 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-27043603016046238482623846917392554693117436562130808621893880276972724625723620669) (9285101180225094212868815587783930174306615835145765566483659270812381043990592487424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (9285101180225094212868815587783930174306615835145765566483659270812381043990592487424 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-333040501013 : Int) * 9285101180225094212868815587783930174306615835145765566483659270812381043990592487424 + (-27043603016046238482623846917392554693117436562130808621893880276972724625723620669 : Int) * 1099511627776) * (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) = (-1419743741731355806901169150303358726549730098866267344826182725157288938406452004253 : Int) * 1099511627776 * 9285101180225094212868815587783930174306615835145765566483659270812381043990592487424 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS04.v.lo + (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (-1419743741731355806901169150303358726549730098866267344826182725157288938406452004253) (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * (-1895249109 : Int) * (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) = (-13521801504455830529700179725197395188477884383552176569982948325317556247136981059 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-13521801504455830529700179725197395188477884383552176569982948325317556247136981059) (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (2321275295056273553217203896945982543576653958786441391620914817703095260997648121856 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-166520250503 : Int) * 4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 + (-13521801504455830529700179725197395188477884383552176569982948325317556247136981059 : Int) * 549755813888) * (2321275295056273553217203896945982543576653958786441391620914817703095260997648121856 : Int) = (-709871870849115946019308202666062597750167966376918965412214839727998699900400489953 : Int) * 549755813888 * 4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS04.v.hi + (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (-709871870849115946019308202666062597750167966376918965412214839727998699900400489953) (2321275295056273553217203896945982543576653958786441391620914817703095260997648121856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : 0 < (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) := by decide +kernel
  have hInt93 : (0 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 ≤ (22589606630305573715491795110301672980772112819074418248930854299250000000 : Int) * 1 := by decide +kernel
  have hBridge94 : (0 : Rat) ≤ ((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) := by simpa only [hBridge11, hBridge66] using N3.le hInt91 hInt92 hInt93
  have hInt95 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (72539852970508548538037621779561954486770436212076293488153588053221726906176503808 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (22589606630305573715491795110301672980772112819074418248930854299250000000 : Int) * (-3790498219 : Int) * (72539852970508548538037621779561954486770436212076293488153588053221726906176503808 : Int) = (-668952060156905223393319234958682812393258710043505090633074233401997015904296875 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo) = N3.frac (-668952060156905223393319234958682812393258710043505090633074233401997015904296875) (72539852970508548538037621779561954486770436212076293488153588053221726906176503808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (72539852970508548538037621779561954486770436212076293488153588053221726906176503808 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1160637647528136776608601948472991271788326979393220695810457408851547630498824060928 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((10029008357 : Int) * 72539852970508548538037621779561954486770436212076293488153588053221726906176503808 + (-668952060156905223393319234958682812393258710043505090633074233401997015904296875 : Int) * 137438953472) * (1160637647528136776608601948472991271788326979393220695810457408851547630498824060928 : Int) = (73989238658207243519189217234787415998539789800453062223615448746881089612755739293 : Int) * 137438953472 * 72539852970508548538037621779561954486770436212076293488153588053221726906176503808 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo)) = N3.frac (73989238658207243519189217234787415998539789800453062223615448746881089612755739293) (1160637647528136776608601948472991271788326979393220695810457408851547630498824060928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (36269926485254274269018810889780977243385218106038146744076794026610863453088251904 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (22589606630305573715491795110301672980772112819074418248930854299250000000 : Int) * (-1895249109 : Int) * (36269926485254274269018810889780977243385218106038146744076794026610863453088251904 : Int) = (-334476029990211960797028470153201581547013444940611479617027670416112358345703125 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 * 549755813888 := by decide +kernel
  have hBridge109 : (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi) = N3.frac (-334476029990211960797028470153201581547013444940611479617027670416112358345703125) (36269926485254274269018810889780977243385218106038146744076794026610863453088251904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (36269926485254274269018810889780977243385218106038146744076794026610863453088251904 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((40116033435 : Int) * 36269926485254274269018810889780977243385218106038146744076794026610863453088251904 + (-334476029990211960797028470153201581547013444940611479617027670416112358345703125 : Int) * 549755813888) * (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Int) = (295956954703237029693791658272364859331936660122030677825577111888235250680500347315 : Int) * 549755813888 * 36269926485254274269018810889780977243385218106038146744076794026610863453088251904 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi)) = N3.frac (295956954703237029693791658272364859331936660122030677825577111888235250680500347315) (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Nat) := by decide +kernel
  have hInt116 : (-336242916948 : Int) * 4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 ≤ (-1419743741731355806901169150303358726549730098866267344826182725157288938406452004253 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1419743741731355806901169150303358726549730098866267344826182725157288938406452004253 : Int) * 1099511627776 < ((-336242916948 : Int) + 1) * 4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS04.v.lo + (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (-336242916948) 1099511627776 := root129_rdn_cert (-336242916948 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (2321275295056273553217203896945982543576653958786441391620914817703095260997648121856 : Nat) := by decide +kernel
  have hInt120 : ((-336242916939 : Int) - 1) * 2321275295056273553217203896945982543576653958786441391620914817703095260997648121856 < (-709871870849115946019308202666062597750167966376918965412214839727998699900400489953 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-709871870849115946019308202666062597750167966376918965412214839727998699900400489953 : Int) * 1099511627776 ≤ (-336242916939 : Int) * 2321275295056273553217203896945982543576653958786441391620914817703095260997648121856 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS04.v.hi + (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (-336242916939) 1099511627776 := root129_rup_cert (-336242916939 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1160637647528136776608601948472991271788326979393220695810457408851547630498824060928 : Nat) := by decide +kernel
  have hInt124 : (70092529230 : Int) * 1160637647528136776608601948472991271788326979393220695810457408851547630498824060928 ≤ (73989238658207243519189217234787415998539789800453062223615448746881089612755739293 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (73989238658207243519189217234787415998539789800453062223615448746881089612755739293 : Int) * 1099511627776 < ((70092529230 : Int) + 1) * 1160637647528136776608601948472991271788326979393220695810457408851547630498824060928 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = N3.frac (70092529230) 1099511627776 := root129_rdn_cert (70092529230 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 : Nat) := by decide +kernel
  have hInt128 : ((70092529247 : Int) - 1) * 4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 < (295956954703237029693791658272364859331936660122030677825577111888235250680500347315 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (295956954703237029693791658272364859331936660122030677825577111888235250680500347315 : Int) * 1099511627776 ≤ (70092529247 : Int) * 4642550590112547106434407793891965087153307917572882783241829635406190521995296243712 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = N3.frac (70092529247) 1099511627776 := root129_rup_cert (70092529247 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 = (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS04.c1 = q11LiteralS005G029082FS05.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 = (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS04.c1) - q11LiteralS005G029082FS04.c0) = q11LiteralS005G029082FS05.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 = (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS04.s1 = q11LiteralS005G029082FS05.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 = (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS04.s1) - q11LiteralS005G029082FS04.s0) = q11LiteralS005G029082FS05.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-336242916948 : Int) * 274877906944 = (-84060729237 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS04.v.lo + (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G029082FS05.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-336242916939 : Int) * 1099511627776 = (-336242916939 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS04.v.hi + (q11LiteralS005G029082FS04.c1 * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G029082FS05.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (70092529230 : Int) * 549755813888 = (35046264615 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS04.d.lo + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).lo))) = q11LiteralS005G029082FS05.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (70092529247 : Int) * 1099511627776 = (70092529247 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS04.d.hi + (((((4 : Nat) : Rat) + 1) * q11LiteralS005G029082FS04.s1) * (q11BTab.getD 4 (pt 0)).hi))) = q11LiteralS005G029082FS05.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_pos hBridge94]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G029082FS06 : FS := ⟨((-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Rat) / 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561), ((1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Rat) / 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329), ((-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Rat) / 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561), ((-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Rat) / 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329), ⟨((-327628895051 : Rat) / 1099511627776), ((-5119201485 : Rat) / 17179869184)⟩, ⟨((9078950973 : Rat) / 137438953472), ((36315803901 : Rat) / 549755813888)⟩⟩
theorem q11LiteralS005G029082FS06_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 6 = q11LiteralS005G029082FS06 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 5 q11LiteralS005G029082FS05 q11LiteralS005G029082FS06
    q11LiteralS005G029082FS05_exact ?_
  have hBridge1 : q11LiteralS005G029082FS06.c0 = N3.frac (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS06.c1 = N3.frac (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS06.s0 = N3.frac (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS06.s1 = N3.frac (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS06.v.lo = N3.frac (-327628895051) (1099511627776) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS06.v.hi = N3.frac (-5119201485) (17179869184) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS06.d.lo = N3.frac (9078950973) (137438953472) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS06.d.hi = N3.frac (36315803901) (549755813888) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-4312205189 : Rat) / 549755813888) = N3.frac (-4312205189) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 5 (pt 0)).lo = ((-4312205189 : Rat) / 549755813888) := by rfl
  have hBridge16 : (q11BTab.getD 5 (pt 0)).lo = N3.frac (-4312205189) (549755813888) := hBridge15.trans hBridge14
  have hBridge17 : ((-8624410377 : Rat) / 1099511627776) = N3.frac (-8624410377) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 5 (pt 0)).hi = ((-8624410377 : Rat) / 1099511627776) := by rfl
  have hBridge19 : (q11BTab.getD 5 (pt 0)).hi = N3.frac (-8624410377) (1099511627776) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS05.c0 = N3.frac (7134577423223487466997764316161667795026455481927983626337612131449658551) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS05.c1 = N3.frac (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS05.s0 = N3.frac (4517921326061114743098359022060334596154422563814883649786170859850000000) (8444750328840286067924185397518094918547481788796872539463637868550341449) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS05.s1 = N3.frac (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS05.v.lo = N3.frac (-84060729237) (274877906944) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS05.v.hi = N3.frac (-336242916939) (1099511627776) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS05.d.lo = N3.frac (35046264615) (549755813888) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS05.d.hi = N3.frac (70092529247) (1099511627776) := by simp only [q11LiteralS005G029082FS05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) = (2174156332518767410863946616443249402552565556358853493074437845296825921877134691617645451218277227342 : Int) * 384872927080489 * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS05.c1) = N3.frac (2174156332518767410863946616443249402552565556358853493074437845296825921877134691617645451218277227342) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2174156332518767410863946616443249402552565556358853493074437845296825921877134691617645451218277227342 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 - (7134577423223487466997764316161667795026455481927983626337612131449658551 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) * (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) = (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS05.c1) - q11LiteralS005G029082FS05.c0) = N3.frac (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) = (106809451372979846512608152192623698439896495058639813302256927147532682382021834163630261260440000000 : Int) * 384872927080489 * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS05.s1) = N3.frac (106809451372979846512608152192623698439896495058639813302256927147532682382021834163630261260440000000) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8444750328840286067924185397518094918547481788796872539463637868550341449 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((106809451372979846512608152192623698439896495058639813302256927147532682382021834163630261260440000000 : Int) * 8444750328840286067924185397518094918547481788796872539463637868550341449 - (4517921326061114743098359022060334596154422563814883649786170859850000000 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) * (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) = (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 * 8444750328840286067924185397518094918547481788796872539463637868550341449 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS05.s1) - q11LiteralS005G029082FS05.s0) = N3.frac (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (5 : Nat) + 1 = 6 := by decide +kernel
  have hBridge59 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge60 : (((5 : Nat) : Rat) + 1) = (6 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((5 : Nat) : Rat) + 1) = N3.frac (6) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6 : Int) * (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) = (-956865509889135921436723952896170137620679162782748916497361710887550788476959880000000 : Int) * 1 * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge66 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) = N3.frac (-956865509889135921436723952896170137620679162782748916497361710887550788476959880000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) := by decide +kernel
  have hInt68 : 0 < (1 : Int) := by decide +kernel
  have hInt69 : (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 1 < (0 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge70 : q11LiteralS005G029082FS05.c1 < (0 : Rat) := by simpa only [hBridge21, hBridge11] using N3.lt hInt67 hInt68 hInt69
  have hInt71 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * (-8624410377 : Int) * (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) = (27996913036341443539179073195094732358243813550607962081903549740225486331592481070777665356002503 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (27996913036341443539179073195094732358243813550607962081903549740225486331592481070777665356002503) (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-84060729237 : Int) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 + (27996913036341443539179073195094732358243813550607962081903549740225486331592481070777665356002503 : Int) * 274877906944) * (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) = (-1064844946133952881793615350565083974100581797111136221080329287793094427210049838962942730110229325 : Int) * 274877906944 * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS05.v.lo + (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (-1064844946133952881793615350565083974100581797111136221080329287793094427210049838962942730110229325) (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * (-4312205189 : Int) * (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 : Int) = (13998456519793842180870346150516709604133576553262403760300532158607872352308597885124932850056971 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (13998456519793842180870346150516709604133576553262403760300532158607872352308597885124932850056971) (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-336242916939 : Int) * 1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 + (13998456519793842180870346150516709604133576553262403760300532158607872352308597885124932850056971 : Int) * 1099511627776) * (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) = (-1064844946101455238973331585145869336750367080188185107023740025576434285723732025084920332863120837 : Int) * 1099511627776 * 1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS05.v.hi + (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (-1064844946101455238973331585145869336750367080188185107023740025576434285723732025084920332863120837) (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-956865509889135921436723952896170137620679162782748916497361710887550788476959880000000 : Int) * 1 < (0 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge94 : ((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (6979656385686982495024843223424267085144820679173565365592630011540917990797642244040711657750528 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-956865509889135921436723952896170137620679162782748916497361710887550788476959880000000 : Int) * (-8624410377 : Int) * (6979656385686982495024843223424267085144820679173565365592630011540917990797642244040711657750528 : Int) = (16117970376721210860160817984848025270416608322834398343799517250978646289560985965790380390625 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 * 1099511627776 := by decide +kernel
  have hBridge99 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi) = N3.frac (16117970376721210860160817984848025270416608322834398343799517250978646289560985965790380390625) (6979656385686982495024843223424267085144820679173565365592630011540917990797642244040711657750528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (6979656385686982495024843223424267085144820679173565365592630011540917990797642244040711657750528 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((35046264615 : Int) * 6979656385686982495024843223424267085144820679173565365592630011540917990797642244040711657750528 + (16117970376721210860160817984848025270416608322834398343799517250978646289560985965790380390625 : Int) * 549755813888) * (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 : Int) = (118032019835541737418069574820270941063271646814603884998754053620093864324006427154218789137569015 : Int) * 549755813888 * 6979656385686982495024843223424267085144820679173565365592630011540917990797642244040711657750528 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi)) = N3.frac (118032019835541737418069574820270941063271646814603884998754053620093864324006427154218789137569015) (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (3489828192843491247512421611712133542572410339586782682796315005770458995398821122020355828875264 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-956865509889135921436723952896170137620679162782748916497361710887550788476959880000000 : Int) * (-4312205189 : Int) * (3489828192843491247512421611712133542572410339586782682796315005770458995398821122020355828875264 : Int) = (8058985189295044404581518290702063370458470311437393666804786864256277940569116799767221328125 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 * 549755813888 := by decide +kernel
  have hBridge109 : (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo) = N3.frac (8058985189295044404581518290702063370458470311437393666804786864256277940569116799767221328125) (3489828192843491247512421611712133542572410339586782682796315005770458995398821122020355828875264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (3489828192843491247512421611712133542572410339586782682796315005770458995398821122020355828875264 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((70092529247 : Int) * 3489828192843491247512421611712133542572410339586782682796315005770458995398821122020355828875264 + (8058985189295044404581518290702063370458470311437393666804786864256277940569116799767221328125 : Int) * 1099511627776) * (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Int) = (236064039727292988563947895264833179246467621015670956549641935031617091795120703545287132305243567 : Int) * 1099511627776 * 3489828192843491247512421611712133542572410339586782682796315005770458995398821122020355828875264 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo)) = N3.frac (236064039727292988563947895264833179246467621015670956549641935031617091795120703545287132305243567) (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Nat) := by decide +kernel
  have hInt116 : (-327628895051 : Int) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 ≤ (-1064844946133952881793615350565083974100581797111136221080329287793094427210049838962942730110229325 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-1064844946133952881793615350565083974100581797111136221080329287793094427210049838962942730110229325 : Int) * 1099511627776 < ((-327628895051 : Int) + 1) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS05.v.lo + (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (-327628895051) 1099511627776 := root129_rdn_cert (-327628895051 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Nat) := by decide +kernel
  have hInt120 : ((-327628895040 : Int) - 1) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 < (-1064844946101455238973331585145869336750367080188185107023740025576434285723732025084920332863120837 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-1064844946101455238973331585145869336750367080188185107023740025576434285723732025084920332863120837 : Int) * 1099511627776 ≤ (-327628895040 : Int) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS05.v.hi + (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (-327628895040) 1099511627776 := root129_rup_cert (-327628895040 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 : Nat) := by decide +kernel
  have hInt124 : (72631607784 : Int) * 1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 ≤ (118032019835541737418069574820270941063271646814603884998754053620093864324006427154218789137569015 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (118032019835541737418069574820270941063271646814603884998754053620093864324006427154218789137569015 : Int) * 1099511627776 < ((72631607784 : Int) + 1) * 1786792034735867518726359865196612373797074093868432733591713282954475005644196414474422184384135168 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = N3.frac (72631607784) 1099511627776 := root129_rdn_cert (72631607784 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 : Nat) := by decide +kernel
  have hInt128 : ((72631607802 : Int) - 1) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 < (236064039727292988563947895264833179246467621015670956549641935031617091795120703545287132305243567 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (236064039727292988563947895264833179246467621015670956549641935031617091795120703545287132305243567 : Int) * 1099511627776 ≤ (72631607802 : Int) * 3573584069471735037452719730393224747594148187736865467183426565908950011288392828948844368768270336 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = N3.frac (72631607802) 1099511627776 := root129_rup_cert (72631607802 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 = (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS05.c1 = q11LiteralS005G029082FS06.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 = (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS05.c1) - q11LiteralS005G029082FS05.c0) = q11LiteralS005G029082FS06.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 = (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS05.s1 = q11LiteralS005G029082FS06.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 = (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS05.s1) - q11LiteralS005G029082FS05.s0) = q11LiteralS005G029082FS06.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-327628895051 : Int) * 1099511627776 = (-327628895051 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS05.v.lo + (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G029082FS06.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-327628895040 : Int) * 17179869184 = (-5119201485 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS05.v.hi + (q11LiteralS005G029082FS05.c1 * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G029082FS06.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (72631607784 : Int) * 137438953472 = (9078950973 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS05.d.lo + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).hi))) = q11LiteralS005G029082FS06.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (72631607802 : Int) * 549755813888 = (36315803901 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS05.d.hi + (((((5 : Nat) : Rat) + 1) * q11LiteralS005G029082FS05.s1) * (q11BTab.getD 5 (pt 0)).lo))) = q11LiteralS005G029082FS06.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_neg (not_le_of_gt hBridge70), if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩
def q11LiteralS005G029082FS07 : FS := ⟨((1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Rat) / 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329), ((-267471720329643008099673399668125075211091828359489937703338263506037778683218282599500084853776240097983942892765119 : Rat) / 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881), ((-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Rat) / 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329), ((400299718074921603370521683176017117610181771207651344627096399207954554605927922246756274123182207862352296560000000 : Rat) / 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881), ⟨((-332970783053 : Rat) / 1099511627776), ((-5202668485 : Rat) / 17179869184)⟩, ⟨((91453770983 : Rat) / 1099511627776), ((91453771005 : Rat) / 1099511627776)⟩⟩
theorem q11LiteralS005G029082FS07_exact : q11FstateFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 7 = q11LiteralS005G029082FS07 := by
  refine q11FourierNext081_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G029082C q11LiteralS005G029082S 6 q11LiteralS005G029082FS06 q11LiteralS005G029082FS07
    q11LiteralS005G029082FS06_exact ?_
  have hBridge1 : q11LiteralS005G029082FS07.c0 = N3.frac (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G029082FS07.c1 = N3.frac (-267471720329643008099673399668125075211091828359489937703338263506037778683218282599500084853776240097983942892765119) (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11LiteralS005G029082FS07.s0 = N3.frac (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11LiteralS005G029082FS07.s1 = N3.frac (400299718074921603370521683176017117610181771207651344627096399207954554605927922246756274123182207862352296560000000) (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11LiteralS005G029082FS07.v.lo = N3.frac (-332970783053) (1099511627776) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11LiteralS005G029082FS07.v.hi = N3.frac (-5202668485) (17179869184) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11LiteralS005G029082FS07.d.lo = N3.frac (91453770983) (1099511627776) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11LiteralS005G029082FS07.d.hi = N3.frac (91453771005) (1099511627776) := by simp only [q11LiteralS005G029082FS07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G029082C = N3.frac (-334872927080489) (384872927080489) := by simp only [q11LiteralS005G029082C, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G029082S = N3.frac (189703170000000) (384872927080489) := by simp only [q11LiteralS005G029082S, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge13 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge14 : ((-5980455295 : Rat) / 1099511627776) = N3.frac (-5980455295) (1099511627776) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : (q11BTab.getD 6 (pt 0)).lo = ((-5980455295 : Rat) / 1099511627776) := by rfl
  have hBridge16 : (q11BTab.getD 6 (pt 0)).lo = N3.frac (-5980455295) (1099511627776) := hBridge15.trans hBridge14
  have hBridge17 : ((-2990227647 : Rat) / 549755813888) = N3.frac (-2990227647) (549755813888) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : (q11BTab.getD 6 (pt 0)).hi = ((-2990227647 : Rat) / 549755813888) := by rfl
  have hBridge19 : (q11BTab.getD 6 (pt 0)).hi = N3.frac (-2990227647) (549755813888) := hBridge18.trans hBridge17
  have hBridge20 : q11LiteralS005G029082FS06.c0 = N3.frac (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11LiteralS005G029082FS06.c1 = N3.frac (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11LiteralS005G029082FS06.s0 = N3.frac (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000) (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : q11LiteralS005G029082FS06.s1 = N3.frac (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge24 : q11LiteralS005G029082FS06.v.lo = N3.frac (-327628895051) (1099511627776) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge25 : q11LiteralS005G029082FS06.v.hi = N3.frac (-5119201485) (17179869184) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge26 : q11LiteralS005G029082FS06.d.lo = N3.frac (9078950973) (137438953472) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge27 : q11LiteralS005G029082FS06.d.hi = N3.frac (36315803901) (549755813888) := by simp only [q11LiteralS005G029082FS06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge32 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-669745854160978 : Int) * (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) = (-748328186512555723585879683791908622245852019963839489127425296172535715525038343131266950560346539335367885785530238 : Int) * 384872927080489 * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge37 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS06.c1) = N3.frac (-748328186512555723585879683791908622245852019963839489127425296172535715525038343131266950560346539335367885785530238) (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge32 hBridge21).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hInt38 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-748328186512555723585879683791908622245852019963839489127425296172535715525038343131266950560346539335367885785530238 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 - (-3246240822561619105938686850023339555916845438697514576990258373024714699472200344111439 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) * (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) = (-267471720329643008099673399668125075211091828359489937703338263506037778683218282599500084853776240097983942892765119 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge42 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS06.c1) - q11LiteralS005G029082FS06.c0) = N3.frac (-267471720329643008099673399668125075211091828359489937703338263506037778683218282599500084853776240097983942892765119) (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge37 hBridge20).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2 : Int) * (-334872927080489 : Int) * (384872927080489 : Int) = (-669745854160978 : Int) * 1 * 384872927080489 := by decide +kernel
  have hBridge47 : ((2 : Rat) * q11LiteralS005G029082C) = N3.frac (-669745854160978) (384872927080489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge13 hBridge9).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (-669745854160978 : Int) * (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) = (376676754733253346488335502655299853496862215933031585291758732387972080331658059660309752088132863759116518980000000 : Int) * 384872927080489 * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge52 : (((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS06.s1) = N3.frac (376676754733253346488335502655299853496862215933031585291758732387972080331658059660309752088132863759116518980000000) (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge47 hBridge23).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((376676754733253346488335502655299853496862215933031585291758732387972080331658059660309752088132863759116518980000000 : Int) * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 - (-159477584981522653572787325482695022936779860463791486082893618481258464746159980000000 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) * (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) = (400299718074921603370521683176017117610181771207651344627096399207954554605927922246756274123182207862352296560000000 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 * 3250155777524682923697327833354597485226029846432416404407764790365899908727799655888561 := by decide +kernel
  have hBridge57 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS06.s1) - q11LiteralS005G029082FS06.s0) = N3.frac (400299718074921603370521683176017117610181771207651344627096399207954554605927922246756274123182207862352296560000000) (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge52 hBridge22).trans (N3.sub hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6 : Nat) + 1 = 7 := by decide +kernel
  have hBridge59 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hBridge60 : (((6 : Nat) : Rat) + 1) = (7 : Rat) := by exact_mod_cast hInt58
  have hBridge61 : (((6 : Nat) : Rat) + 1) = N3.frac (7) (1) := hBridge60.trans hBridge59
  have hInt62 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7 : Int) * (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) = (-3936922142557997190309814514933011669667087120141474958075928262356451679511239705498509766519870000000 : Int) * 1 * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge66 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) = N3.frac (-3936922142557997190309814514933011669667087120141474958075928262356451679511239705498509766519870000000) (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge23).trans (N3.mul hInt62 hInt63 hInt64 hInt65)
  have hInt67 : 0 < (1 : Int) := by decide +kernel
  have hInt68 : 0 < (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) := by decide +kernel
  have hInt69 : (0 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 ≤ (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * 1 := by decide +kernel
  have hBridge70 : (0 : Rat) ≤ q11LiteralS005G029082FS06.c1 := by simpa only [hBridge11, hBridge21] using N3.le hInt67 hInt68 hInt69
  have hInt71 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1375375760985792215800593348176623227955016287795138311642860392899062827204692266661943515884575123341382783074304 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * (-5980455295 : Int) * (1375375760985792215800593348176623227955016287795138311642860392899062827204692266661943515884575123341382783074304 : Int) = (-6682151502129466077429324933086973210270721184839509923101533546500977348699936756336223464513802122517691337945 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 * 1099511627776 := by decide +kernel
  have hBridge75 : (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (-6682151502129466077429324933086973210270721184839509923101533546500977348699936756336223464513802122517691337945) (1375375760985792215800593348176623227955016287795138311642860392899062827204692266661943515884575123341382783074304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge16).trans (N3.mul hInt71 hInt72 hInt73 hInt74)
  have hInt76 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1375375760985792215800593348176623227955016287795138311642860392899062827204692266661943515884575123341382783074304 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (343843940246448053950148337044155806988754071948784577910715098224765706801173066665485878971143780835345695768576 : Int) ≠ 0 := by decide +kernel
  have hInt79 : ((-327628895051 : Int) * 1375375760985792215800593348176623227955016287795138311642860392899062827204692266661943515884575123341382783074304 + (-6682151502129466077429324933086973210270721184839509923101533546500977348699936756336223464513802122517691337945 : Int) * 1099511627776) * (343843940246448053950148337044155806988754071948784577910715098224765706801173066665485878971143780835345695768576 : Int) = (-104128035701900351102657039683450164820498809075298895327736206762621541302984369974475315030953759391897499623931 : Int) * 1099511627776 * 1375375760985792215800593348176623227955016287795138311642860392899062827204692266661943515884575123341382783074304 := by decide +kernel
  have hBridge80 : (q11LiteralS005G029082FS06.v.lo + (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (-104128035701900351102657039683450164820498809075298895327736206762621541302984369974475315030953759391897499623931) (343843940246448053950148337044155806988754071948784577910715098224765706801173066665485878971143780835345695768576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge24 hBridge75).trans (N3.add hInt76 hInt77 hInt78 hInt79)
  have hInt81 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * (-2990227647 : Int) * (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) = (-3341075750506067253877500994422715160334603728784448647899983942417411311926429239522988162585921398454276362137 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 * 549755813888 := by decide +kernel
  have hBridge85 : (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (-3341075750506067253877500994422715160334603728784448647899983942417411311926429239522988162585921398454276362137) (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge21 hBridge19).trans (N3.mul hInt81 hInt82 hInt83 hInt84)
  have hInt86 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt87 : (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) ≠ 0 := by decide +kernel
  have hInt89 : ((-5119201485 : Int) * 687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 + (-3341075750506067253877500994422715160334603728784448647899983942417411311926429239522988162585921398454276362137 : Int) * 17179869184) * (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) = (-208256071396362103098877737634958349835887116180326856758663736803847985291509970475404765395518955936840692316217 : Int) * 17179869184 * 687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 := by decide +kernel
  have hBridge90 : (q11LiteralS005G029082FS06.v.hi + (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (-208256071396362103098877737634958349835887116180326856758663736803847985291509970475404765395518955936840692316217) (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge25 hBridge85).trans (N3.add hInt86 hInt87 hInt88 hInt89)
  have hInt91 : 0 < (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) := by decide +kernel
  have hInt92 : 0 < (1 : Int) := by decide +kernel
  have hInt93 : (-3936922142557997190309814514933011669667087120141474958075928262356451679511239705498509766519870000000 : Int) * 1 < (0 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge94 : ((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) < (0 : Rat) := by simpa only [hBridge66, hBridge11] using N3.lt hInt91 hInt92 hInt93
  have hInt95 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (5372561566350750842971067766314934484199282374199759029854923409761964168768329166648216858924121575552276496384 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (-3936922142557997190309814514933011669667087120141474958075928262356451679511239705498509766519870000000 : Int) * (-2990227647 : Int) * (5372561566350750842971067766314934484199282374199759029854923409761964168768329166648216858924121575552276496384 : Int) = (91971042459089050776661936390582701934469962442223820085912551681929149850735096989263920477712736319108515625 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 * 549755813888 := by decide +kernel
  have hBridge99 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi) = N3.frac (91971042459089050776661936390582701934469962442223820085912551681929149850735096989263920477712736319108515625) (5372561566350750842971067766314934484199282374199759029854923409761964168768329166648216858924121575552276496384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge19).trans (N3.mul hInt95 hInt96 hInt97 hInt98)
  have hInt100 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (5372561566350750842971067766314934484199282374199759029854923409761964168768329166648216858924121575552276496384 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (171921970123224026975074168522077903494377035974392288955357549112382853400586533332742939485571890417672847884288 : Int) ≠ 0 := by decide +kernel
  have hInt103 : ((9078950973 : Int) * 5372561566350750842971067766314934484199282374199759029854923409761964168768329166648216858924121575552276496384 + (91971042459089050776661936390582701934469962442223820085912551681929149850735096989263920477712736319108515625 : Int) * 137438953472) * (171921970123224026975074168522077903494377035974392288955357549112382853400586533332742939485571890417672847884288 : Int) = (14299905599474122267745209682474990992316042398619707542812621028435490573282832056104661629094934577931275948117 : Int) * 137438953472 * 5372561566350750842971067766314934484199282374199759029854923409761964168768329166648216858924121575552276496384 := by decide +kernel
  have hBridge104 : (q11LiteralS005G029082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi)) = N3.frac (14299905599474122267745209682474990992316042398619707542812621028435490573282832056104661629094934577931275948117) (171921970123224026975074168522077903494377035974392288955357549112382853400586533332742939485571890417672847884288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge99).trans (N3.add hInt100 hInt101 hInt102 hInt103)
  have hInt105 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (10745123132701501685942135532629868968398564748399518059709846819523928337536658333296433717848243151104552992768 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (-3936922142557997190309814514933011669667087120141474958075928262356451679511239705498509766519870000000 : Int) * (-5980455295 : Int) * (10745123132701501685942135532629868968398564748399518059709846819523928337536658333296433717848243151104552992768 : Int) = (183942084948935305792058225830460829766854078553721758297930376473826489251129972724709401154632580189153515625 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 * 1099511627776 := by decide +kernel
  have hBridge109 : (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo) = N3.frac (183942084948935305792058225830460829766854078553721758297930376473826489251129972724709401154632580189153515625) (10745123132701501685942135532629868968398564748399518059709846819523928337536658333296433717848243151104552992768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge66 hBridge16).trans (N3.mul hInt105 hInt106 hInt107 hInt108)
  have hInt110 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (10745123132701501685942135532629868968398564748399518059709846819523928337536658333296433717848243151104552992768 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) ≠ 0 := by decide +kernel
  have hInt113 : ((36315803901 : Int) * 10745123132701501685942135532629868968398564748399518059709846819523928337536658333296433717848243151104552992768 + (183942084948935305792058225830460829766854078553721758297930376473826489251129972724709401154632580189153515625 : Int) * 549755813888) * (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Int) = (57199622411123022850331223204762303089055712876534309776488684322790504527639930975830024527394129314502791269429 : Int) * 549755813888 * 10745123132701501685942135532629868968398564748399518059709846819523928337536658333296433717848243151104552992768 := by decide +kernel
  have hBridge114 : (q11LiteralS005G029082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo)) = N3.frac (57199622411123022850331223204762303089055712876534309776488684322790504527639930975830024527394129314502791269429) (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge109).trans (N3.add hInt110 hInt111 hInt112 hInt113)
  have hInt115 : 0 < (343843940246448053950148337044155806988754071948784577910715098224765706801173066665485878971143780835345695768576 : Nat) := by decide +kernel
  have hInt116 : (-332970783053 : Int) * 343843940246448053950148337044155806988754071948784577910715098224765706801173066665485878971143780835345695768576 ≤ (-104128035701900351102657039683450164820498809075298895327736206762621541302984369974475315030953759391897499623931 : Int) * 1099511627776 := by decide +kernel
  have hInt117 : (-104128035701900351102657039683450164820498809075298895327736206762621541302984369974475315030953759391897499623931 : Int) * 1099511627776 < ((-332970783053 : Int) + 1) * 343843940246448053950148337044155806988754071948784577910715098224765706801173066665485878971143780835345695768576 := by decide +kernel
  have hBridge118 : (rdn (q11LiteralS005G029082FS06.v.lo + (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (-332970783053) 1099511627776 := root129_rdn_cert (-332970783053 : Int) hInt115 hBridge80 hInt116 hInt117
  have hInt119 : 0 < (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Nat) := by decide +kernel
  have hInt120 : ((-332970783040 : Int) - 1) * 687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 < (-208256071396362103098877737634958349835887116180326856758663736803847985291509970475404765395518955936840692316217 : Int) * 1099511627776 := by decide +kernel
  have hInt121 : (-208256071396362103098877737634958349835887116180326856758663736803847985291509970475404765395518955936840692316217 : Int) * 1099511627776 ≤ (-332970783040 : Int) * 687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 := by decide +kernel
  have hBridge122 : (rup (q11LiteralS005G029082FS06.v.hi + (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (-332970783040) 1099511627776 := root129_rup_cert (-332970783040 : Int) hInt119 hBridge90 hInt120 hInt121
  have hInt123 : 0 < (171921970123224026975074168522077903494377035974392288955357549112382853400586533332742939485571890417672847884288 : Nat) := by decide +kernel
  have hInt124 : (91453770983 : Int) * 171921970123224026975074168522077903494377035974392288955357549112382853400586533332742939485571890417672847884288 ≤ (14299905599474122267745209682474990992316042398619707542812621028435490573282832056104661629094934577931275948117 : Int) * 1099511627776 := by decide +kernel
  have hInt125 : (14299905599474122267745209682474990992316042398619707542812621028435490573282832056104661629094934577931275948117 : Int) * 1099511627776 < ((91453770983 : Int) + 1) * 171921970123224026975074168522077903494377035974392288955357549112382853400586533332742939485571890417672847884288 := by decide +kernel
  have hBridge126 : (rdn (q11LiteralS005G029082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = N3.frac (91453770983) 1099511627776 := root129_rdn_cert (91453770983 : Int) hInt123 hBridge104 hInt124 hInt125
  have hInt127 : 0 < (687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 : Nat) := by decide +kernel
  have hInt128 : ((91453771005 : Int) - 1) * 687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 < (57199622411123022850331223204762303089055712876534309776488684322790504527639930975830024527394129314502791269429 : Int) * 1099511627776 := by decide +kernel
  have hInt129 : (57199622411123022850331223204762303089055712876534309776488684322790504527639930975830024527394129314502791269429 : Int) * 1099511627776 ≤ (91453771005 : Int) * 687687880492896107900296674088311613977508143897569155821430196449531413602346133330971757942287561670691391537152 := by decide +kernel
  have hBridge130 : (rup (q11LiteralS005G029082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = N3.frac (91453771005) 1099511627776 := root129_rup_cert (91453771005 : Int) hInt127 hBridge114 hInt128 hInt129
  have hInt131 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt132 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt133 : (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 = (1117331569674322944241542889601513727270612627301565661666154724847078277290247139341959325609138613671 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge134 : q11LiteralS005G029082FS06.c1 = q11LiteralS005G029082FS07.c0 := by simpa only [hBridge21, hBridge1] using N3.eq hInt131 hInt132 hInt133
  have hInt135 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt136 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (-267471720329643008099673399668125075211091828359489937703338263506037778683218282599500084853776240097983942892765119 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 = (-267471720329643008099673399668125075211091828359489937703338263506037778683218282599500084853776240097983942892765119 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 := by decide +kernel
  have hBridge138 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS06.c1) - q11LiteralS005G029082FS06.c0) = q11LiteralS005G029082FS07.c1 := by simpa only [hBridge42, hBridge2] using N3.eq hInt135 hInt136 hInt137
  have hInt139 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 = (-562417448936856741472830644990430238523869588591639279725132608908064525644462815071215680931410000000 : Int) * 1250896967563487319967492429147226383024659560574162525556730900370041879072862017585015124390861386329 := by decide +kernel
  have hBridge142 : q11LiteralS005G029082FS06.s1 = q11LiteralS005G029082FS07.s0 := by simpa only [hBridge23, hBridge3] using N3.eq hInt139 hInt140 hInt141
  have hInt143 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt144 : (481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (400299718074921603370521683176017117610181771207651344627096399207954554605927922246756274123182207862352296560000000 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 = (400299718074921603370521683176017117610181771207651344627096399207954554605927922246756274123182207862352296560000000 : Int) * 481436377382266869185491886953096630095954942599983555155785093696299114551236751779765833196980196154816057107234881 := by decide +kernel
  have hBridge146 : ((((2 : Rat) * q11LiteralS005G029082C) * q11LiteralS005G029082FS06.s1) - q11LiteralS005G029082FS06.s0) = q11LiteralS005G029082FS07.s1 := by simpa only [hBridge57, hBridge4] using N3.eq hInt143 hInt144 hInt145
  have hInt147 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt148 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt149 : (-332970783053 : Int) * 1099511627776 = (-332970783053 : Int) * 1099511627776 := by decide +kernel
  have hBridge150 : (rdn (q11LiteralS005G029082FS06.v.lo + (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G029082FS07.v.lo := by simpa only [hBridge118, hBridge5] using N3.eq hInt147 hInt148 hInt149
  have hInt151 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt153 : (-332970783040 : Int) * 17179869184 = (-5202668485 : Int) * 1099511627776 := by decide +kernel
  have hBridge154 : (rup (q11LiteralS005G029082FS06.v.hi + (q11LiteralS005G029082FS06.c1 * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G029082FS07.v.hi := by simpa only [hBridge122, hBridge6] using N3.eq hInt151 hInt152 hInt153
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (91453770983 : Int) * 1099511627776 = (91453770983 : Int) * 1099511627776 := by decide +kernel
  have hBridge158 : (rdn (q11LiteralS005G029082FS06.d.lo + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).hi))) = q11LiteralS005G029082FS07.d.lo := by simpa only [hBridge126, hBridge7] using N3.eq hInt155 hInt156 hInt157
  have hInt159 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (91453771005 : Int) * 1099511627776 = (91453771005 : Int) * 1099511627776 := by decide +kernel
  have hBridge162 : (rup (q11LiteralS005G029082FS06.d.hi + (((((6 : Nat) : Rat) + 1) * q11LiteralS005G029082FS06.s1) * (q11BTab.getD 6 (pt 0)).lo))) = q11LiteralS005G029082FS07.d.hi := by simpa only [hBridge130, hBridge8] using N3.eq hInt159 hInt160 hInt161
  simp only [q11FSFields081, q11FourierStep081, add, smul, rnd, if_pos hBridge70, if_neg (not_le_of_gt hBridge94)]
  exact ⟨hBridge134, hBridge138, hBridge142, hBridge146, hBridge150, hBridge154, hBridge158, hBridge162⟩

end Li2Lean.P0.Q11Data
end
