/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine112.Core

/-!
# Nat-only weighted q11 frequency row check

Lean engineering of our v13 q11 frequency lower bound (no new mathematics): the exterior
contour potential enclosure of `Li2Lean.P0.Q11NuHiF` is replaced by a fixed-point natural
number enclosure (square-root witness, parameter bracket, power recurrence on `2^64`,
signed Fourier coefficient table on `2^40`, existing fixed-point logarithm), and the
row floor comparison is one cross-multiplied natural number inequality.
Soundness: `Li2Lean.P0.Q11FrequencyLower.NatNu.Sound`.
-/

@[expose] public section
namespace Li2Lean.P0.Q11Data.NatNu

open Li2Lean.P0.CA.Frequency
open Li2Lean.P0.Q11Data.PrefixSpine112

def sqrtScale : Nat := 18446744073709551616
def powerScale : Nat := 18446744073709551616

/-- Row `[ln/ld, hn/hd]` with floor `floorNum/floorDen` and square-root witness `sqrt`. -/
structure Row where
  ln : Nat
  ld : Nat
  hn : Nat
  hd : Nat
  floorNum : Nat
  floorDen : Nat
  sqrt : Nat

def packedCoefficients : Nat := 4435247452332809401562711868930535626739135756125599212255214113256217738934523510069131987617864363084097861725851656485857489654303556964568844376615435430463365069201367309015484790396509010906238962236648625703605812431808121956789490387437457351302619068367021351285567345232328284370327029946113087824188559005147079939740306982357993405306735173557694859601978100493704720599372614539886614860277291530753175172532707493988574246399867705505637346743527878248605525404195622953019355241613316638080189844414738015715042284383705466184130994640623323881755290245917987315908608

/-- Entry `index` of the packed signed table: sign flag and magnitude on `2^40`. -/
def coefficient (packed index : Nat) : Bool × Nat :=
  let word := Nat.land (Nat.shiftRight packed (Nat.mul 40 index)) 1099511627775
  (Nat.blt 549755813887 word, Nat.land word 549755813887)

/-- Fused power recurrence and signed term sums. -/
def sums (packed uLo uHi : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, pos, neg => (pos, neg)
  | fuel + 1, index, a, b, pos, neg =>
      let (negative, magnitude) := coefficient packed index
      let pos' := cond negative pos (Nat.add pos (Nat.mul magnitude a))
      let neg' := cond negative (Nat.add neg (Nat.mul magnitude b)) neg
      let a' := Nat.div (Nat.mul a uLo) powerScale
      let b' := Nat.div (Nat.add (Nat.mul b uHi) 18446744073709551615) powerScale
      sums packed uLo uHi fuel (Nat.succ index) a' b' pos' neg'

def xN (r : Row) : Nat := Nat.add (Nat.mul 10000 r.hn) (Nat.mul 11281 r.hd)
def deltaN (r : Row) : Nat := Nat.mul 32302589 (Nat.mul r.hd r.hd)
def scaledN (r : Row) : Nat :=
  Nat.mul (Nat.sub (Nat.mul (xN r) (xN r)) (deltaN r)) 340282366920938463463374607431768211456
def rLoN (r : Row) : Nat := Nat.add (Nat.mul (xN r) sqrtScale) r.sqrt
def rDenN (r : Row) : Nat := Nat.mul (Nat.mul 20000 r.hd) sqrtScale
def gN (r : Row) : Nat := Nat.mul (Nat.mul 24233 r.hd) (Nat.mul sqrtScale powerScale)
def uLoN (r : Row) : Nat := Nat.div (gN r) (Nat.succ (rLoN r))
def uHiN (r : Row) : Nat := Nat.div (Nat.add (gN r) (Nat.sub (rLoN r) 1)) (rLoN r)
def lHiN (r : Row) : Nat := (logMantGe (Nat.succ (rLoN r)) (rDenN r)).2
def sumsN (packed : Nat) (r : Row) : Nat × Nat :=
  sums packed (uLoN r) (uHiN r) 49 0 powerScale powerScale 0 0

/-- Guards of the contour enclosure: positive discriminant, square-root bracket, radius order. -/
def guardN (r : Row) : Bool :=
  Nat.blt 0 r.hd && Nat.ble r.hd (Nat.mul 2 r.hn) && Nat.blt (deltaN r) (Nat.mul (xN r) (xN r)) &&
    Nat.ble (Nat.mul r.sqrt r.sqrt) (scaledN r) &&
    Nat.blt (scaledN r) (Nat.mul (Nat.succ r.sqrt) (Nat.succ r.sqrt)) &&
    Nat.blt 0 (rLoN r) && Nat.ble (rDenN r) (Nat.succ (rLoN r))

/-- Strict row floor comparison, cross-multiplied by `floorDen * ld * C`,
`C = lcm(2^60 * 3*10^12, 2*10^12, 10^9, 2^104)`. -/
def lowerCheck (row : Row) (weighted : Int) (lHi pos neg : Nat) : Bool :=
  let common := 14855280471424563298789490688000000000000
  let atLeft := Nat.mul common row.ld
  let affinePositive := Nat.mul row.ln 35621406806662891438832043044043227136000
  let fixedNegative := 12576088123310263498037339509672787312640
  let logNegative := Nat.mul lHi 5810425938448054484992
  let fourierPositive := Nat.mul pos 732421875
  let fourierNegative := Nat.mul neg 732421875
  let (weightedPositive, weightedNegative) := match weighted with
    | .ofNat n => (Nat.mul n 12884901888000000000000, 0)
    | .negSucc n => (0, Nat.mul (Nat.succ n) 12884901888000000000000)
  let lhsBound := Nat.mul row.ld (Nat.add (Nat.add fixedNegative logNegative)
    (Nat.add fourierNegative weightedNegative))
  let rhsBound := Nat.add affinePositive (Nat.mul row.ld (Nat.add fourierPositive weightedPositive))
  let lhs := Nat.add (Nat.mul row.floorNum atLeft) (Nat.mul row.floorDen lhsBound)
  Nat.blt lhs (Nat.mul row.floorDen rhsBound)

def weightedEnd (n d : Nat) : List Int :=
  q11EndValsWeighted (Int.ofNat n) d

/-- One chained row: adjacency and source guards, contour guards, floor comparison. -/
def chainStep (packed : Nat) (row : Row) (ln ld : Nat) (vl vh : List Int) : Bool :=
  Nat.beq row.ln ln && Nat.beq row.ld ld && Nat.blt 0 row.ld && Nat.blt 0 row.floorDen &&
    Nat.ble row.ld (Nat.mul 2 row.ln) && Nat.ble (Nat.mul 10 row.hn) (Nat.mul 81 row.hd) &&
    guardN row &&
    lowerCheck row (termsLowV (Int.ofNat ln) ld (Int.ofNat row.hn) row.hd
      q11FrequencyTermsIWeighted vl vh) (lHiN row) (sumsN packed row).1 (sumsN packed row).2

/-- Six chained rows sharing each endpoint vector once. -/
def chainSix (packed : Nat) (a b c d e f : Row) : Bool :=
  let va := weightedEnd a.ln a.ld
  let vb := weightedEnd a.hn a.hd
  let vc := weightedEnd b.hn b.hd
  let vd := weightedEnd c.hn c.hd
  let ve := weightedEnd d.hn d.hd
  let vf := weightedEnd e.hn e.hd
  let vg := weightedEnd f.hn f.hd
  chainStep packed a a.ln a.ld va vb &&
  chainStep packed b a.hn a.hd vb vc &&
  chainStep packed c b.hn b.hd vc vd &&
  chainStep packed d c.hn c.hd vd ve &&
  chainStep packed e d.hn d.hd ve vf &&
  chainStep packed f e.hn e.hd vf vg

/-- The integer row encoded by a natural row. -/
def Row.toRowI (r : Row) : RowI :=
  ((r.ln : ℤ), r.ld, (r.hn : ℤ), r.hd, ((r.floorNum : ℤ) : ℚ) / (r.floorDen : ℚ))

end Li2Lean.P0.Q11Data.NatNu
end
