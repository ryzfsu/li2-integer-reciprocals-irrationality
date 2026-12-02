/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedTraverse
public import Li2Lean.P0.CA.Contour.NatCheck.FixedFourier

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

structure ScaledInterval where
  ticks : TickInterval
  den : Nat

namespace ScaledInterval

def decode (x : ScaledInterval) : QI := x.ticks.decode x.den

def sub (x y : ScaledInterval) : ScaledInterval :=
  ⟨sumAt x.ticks x.den y.ticks.neg y.den, Nat.mul x.den y.den⟩

def twice (x : ScaledInterval) : ScaledInterval := ⟨x.ticks.extend 2, x.den⟩

theorem sub_pos {x y : ScaledInterval} (hx : 0 < x.den) (hy : 0 < y.den) :
    0 < (x.sub y).den := Nat.mul_pos hx hy

theorem sub_val {x y : ScaledInterval} (hx : 0 < x.den) (hy : 0 < y.den) :
    (x.sub y).decode = QI.sub x.decode y.decode := by
  change (sumAt x.ticks x.den y.ticks.neg y.den).decode (Nat.mul x.den y.den) = _
  rw [sumAt_val _ _ _ _ hx.ne' hy.ne', TickInterval.neg_val]
  simp [decode, QI.add, QI.sub, QI.neg, sub_eq_add_neg]

end ScaledInterval

structure ValueWitness where
  pinned : SegmentWitness
  frequency : SegmentWitness
  atZero : ReductionWitness
  atMinusTwo : ReductionWitness

structure ValueTables where
  pinnedMass : List Nat
  frequencyMass : List Nat
  coeffs : List TickInterval
  massLogWitness : ReductionWitness

def ValueTables.Sound (t : ValueTables) : Prop :=
  t.pinnedMass = ConfigData.pinnedMassUnits ∧ t.pinnedMass.length = 32 ∧
  t.frequencyMass = ConfigData.frequencyMassUnits ∧ t.frequencyMass.length = 160 ∧
  t.coeffs.length = 48 ∧
  t.coeffs.map (fun x => x.decode coeffDen) = bLit ∧
  logWitnessOK 24233 20000 t.massLogWitness = true

structure EdgeInputs where
  p : EdgeTicks × EdgeWalk
  f : EdgeTicks × EdgeWalk
  e0 : EdgeTicks
  e2 : EdgeTicks

def edgeInputs (q : Coordinates) (t : ValueTables) (w : ValueWitness) : EdgeInputs :=
  ⟨runWalk q q.pinned true t.pinnedMass w.pinned,
   runWalk q q.frequency false t.frequencyMass w.frequency,
   edgeTicks q.x q.y q.den w.atZero, edgeTicks q.minusTwo q.y q.den w.atMinusTwo⟩

def valueWitnessOK (q : Coordinates) (e : EdgeInputs) (w : ValueWitness) : Bool :=
  e.p.2.ok && e.f.2.ok && edgeOK q.x q.y q.den w.atZero && edgeOK q.minusTwo q.y q.den w.atMinusTwo

def segmentTicks (p0 pn f0 e0 e2 ps fs : TickInterval) (d : Nat)
    (linear constant : ScaledInterval) : ScaledInterval :=
  let base := ((p0.sub pn).add (e0.sub e2)).sub (f0.sub e0)
  let v := ((base.extend massDen).sub (ps.extend 2)).sub fs
  let value : ScaledInterval := ⟨v, Nat.mul d massDen⟩
  (value.sub linear).sub constant

def weightLogTwo (n : Z) (d : Nat) : ScaledInterval :=
  ⟨logTwoTicks.smul n, Nat.mul d constantDen⟩

def valueConstant : ScaledInterval :=
  ⟨(pt (Z.nat constantDen)).add logTwoTicks, Nat.mul 2 constantDen⟩

def massLog (t : ValueTables) : ScaledInterval :=
  ⟨(logTicks 24233 20000 t.massLogWitness).smul (Z.nat 267885951940), Nat.mul massDen grid⟩

def valuesOf (q : Coordinates) (t : ValueTables) (e : EdgeInputs)
    (f : FourierTicks) : ScaledInterval × ScaledInterval :=
  let p := e.p
  let h := e.f
  let v := segmentTicks p.1.g p.2.last.g h.1.g e.e0.g e.e2.g p.2.w h.2.w grid
    (weightLogTwo q.x q.den) valueConstant
  let deriv := edgeDerivativeTicks q.xp q.yp
  let d := segmentTicks (deriv p.1) (deriv p.2.last) (deriv h.1) (deriv e.e0) (deriv e.e2)
    p.2.d h.2.d (Nat.mul q.den twiceGrid) (weightLogTwo q.xp q.den) ⟨zero, 1⟩
  let mass := (massLog t).sub ⟨f.v, grid⟩
  (v.sub mass.twice, d.sub (ScaledInterval.mk f.d grid).twice)

private theorem extendConst_val (i : TickInterval) (d n : Nat) :
    (i.extend n).decode d = QI.smul (n : ℚ) (i.decode d) := by
  have h (z : Z) : (z.mulNat n).val = ((Z.nat n).mul z).val := by simp [mul_comm]
  rw [QI.smul, ite_eq_left (Nat.cast_nonneg n)]
  simp only [TickInterval.extend, TickInterval.decode, h, Z.val_mul, Z.val_nat, Int.cast_mul,
    Int.cast_natCast, mul_div_assoc]

private theorem ScaledInterval.twice_val (x : ScaledInterval) :
    x.twice.decode = QI.smul 2 x.decode := by
  exact extendConst_val x.ticks x.den 2

private theorem valueConstant_val : valueConstant.decode = QI.add (QI.pt (1 / 2)) (QI.smul (1 / 2) L2) := by
  have h : logTwoTicks.decode (Nat.mul 2 constantDen) = QI.smul (1 / 2) L2 := by
    rw [← logTwoTicks_val, QI.smul, ite_eq_left (by norm_num : (0 : ℚ) ≤ 1 / 2)]
    simp only [TickInterval.decode, cast_natMul, Nat.cast_ofNat]
    congr 1 <;> ring
  have hpt : (pt (Z.nat constantDen)).decode (Nat.mul 2 constantDen) = QI.pt (1 / 2) := by
    rw [pt_val, Z.val_nat, Int.cast_natCast]
    norm_num [constantDen, cast_natMul]
  unfold valueConstant ScaledInterval.decode
  rw [add_val, h, hpt]

private theorem weightLogTwo_val (n : Z) {d : Nat} (hd : 0 < d) :
    (weightLogTwo n d).decode = QI.smul ((n.val : ℚ) / d) L2 := by
  change (logTwoTicks.smul n).decode (Nat.mul d constantDen) = _
  rw [smul_val _ _ _ _ hd, logTwoTicks_val]

private theorem massLog_val (t : ValueTables) (h : t.Sound) : (massLog t).decode = MLC := by
  change ((logTicks 24233 20000 t.massLogWitness).smul (Z.nat 267885951940)).decode
    (Nat.mul massDen grid) = _
  rw [smul_val _ _ _ _ (by decide), logTicks_val _ _ _ h.2.2.2.2.2.2]
  rfl

private theorem segment_val (p0 pn f0 e0 e2 ps fs : TickInterval) (d : Nat)
    (linear constant : ScaledInterval) (hd : 0 < d) (hl : 0 < linear.den) (hc : 0 < constant.den) :
    (segmentTicks p0 pn f0 e0 e2 ps fs d linear constant).decode =
      QI.sub (QI.sub (QI.sub
        (QI.add (QI.sub (p0.decode d) (pn.decode d)) (QI.sub (e0.decode d) (e2.decode d)))
        (QI.add (QI.add linear.decode (QI.sub (f0.decode d) (e0.decode d))) constant.decode))
        (QI.smul 2 (ps.decode (Nat.mul d massDen)))) (fs.decode (Nat.mul d massDen)) := by
  let base := ((p0.sub pn).add (e0.sub e2)).sub (f0.sub e0)
  let m := Nat.mul d massDen
  let a : ScaledInterval := ⟨((base.extend massDen).sub (ps.extend 2)).sub fs, m⟩
  have hm : 0 < m := Nat.mul_pos hd (by decide)
  change ((a.sub linear).sub constant).decode = _
  rw [ScaledInterval.sub_val (ScaledInterval.sub_pos hm hl) hc, ScaledInterval.sub_val hm hl]
  change QI.sub (QI.sub ((((base.extend massDen).sub (ps.extend 2)).sub fs).decode m)
      linear.decode) constant.decode = _
  rw [sub_val, sub_val, extend_val _ _ _ (by decide), extendConst_val, sub_val, add_val, sub_val, sub_val, sub_val]
  simp only [m, QI.sub, QI.add]
  congr 1 <;> ring

private theorem positiveCoordinates (c s : Z) (d : Nat) (hd : 0 < d) :
    0 < (Coordinates.ofCircle c s d).den := Nat.mul_pos (by decide) hd

private theorem decode_x (c s : Z) (d : Nat) (hd : 0 < d) :
    let q := Coordinates.ofCircle c s d
    (q.x.val : ℚ) / q.den = ellXq ((c.val : ℚ) / d) := by
  have hdq := (divNat_pos hd).ne'
  simp only [Coordinates.ofCircle, Z.val_mulNat, Z.val_add, Z.val_nat, Int.cast_mul,
    Int.cast_add, Int.cast_natCast, cast_natMul, Nat.cast_ofNat, ellXq]
  field_simp [hdq] <;> ring

private theorem decode_y (c s : Z) (d : Nat) (hd : 0 < d) :
    let q := Coordinates.ofCircle c s d
    (q.y.val : ℚ) / q.den = ellYq ((s.val : ℚ) / d) := by
  have hdq := (divNat_pos hd).ne'
  simp only [Coordinates.ofCircle, Z.val_mulNat, Int.cast_mul, Int.cast_natCast,
    cast_natMul, Nat.cast_ofNat, ellYq]
  field_simp [hdq] <;> ring

private theorem decode_xp (c s : Z) (d : Nat) (hd : 0 < d) :
    let q := Coordinates.ofCircle c s d
    (q.xp.val : ℚ) / q.den = -(12783 / 10000) * ((s.val : ℚ) / d) := by
  have hdq := (divNat_pos hd).ne'
  simp only [Coordinates.ofCircle, Z.val_neg, Z.val_mulNat, Int.cast_neg,
    Int.cast_mul, Int.cast_natCast, cast_natMul, Nat.cast_ofNat]
  field_simp [hdq] <;> ring

private theorem decode_yp (c s : Z) (d : Nat) (hd : 0 < d) :
    let q := Coordinates.ofCircle c s d
    (q.yp.val : ℚ) / q.den = 229 / 200 * ((c.val : ℚ) / d) :=
  decode_y s c d hd

private theorem pinned_eq (c s : Z) (d j : Nat) (hd : 0 < d) :
    let q := Coordinates.ofCircle c s d
    q.realEdge (q.pinned j) = edge ((q.x.val : ℚ) / q.den - (1 / 4 + (j : ℚ) / 32))
      ((q.y.val : ℚ) / q.den) := by
  have hdq := (divNat_pos hd).ne'
  unfold Coordinates.realEdge Coordinates.pinned
  congr 1
  simp only [Coordinates.ofCircle, Z.val_sub, Z.val_nat, Int.cast_sub, Int.cast_natCast,
    cast_natMul, cast_natAdd, Nat.cast_ofNat]
  field_simp [hdq] <;> ring

private theorem frequency_eq (c s : Z) (d j : Nat) (hd : 0 < d) :
    let q := Coordinates.ofCircle c s d
    q.realEdge (q.frequency j) = edge ((q.x.val : ℚ) / q.den + (1 / 2 + (j : ℚ) / 32))
      ((q.y.val : ℚ) / q.den) := by
  have hdq := (divNat_pos hd).ne'
  unfold Coordinates.realEdge Coordinates.frequency
  congr 1
  simp only [Coordinates.ofCircle, Z.val_add, Z.val_nat, Int.cast_add, Int.cast_natCast,
    cast_natMul, cast_natAdd, Nat.cast_ofNat]
  field_simp [hdq] <;> ring

private theorem edgeMinusTwo_eq (q : Coordinates) (h : 0 < q.den) :
    q.realEdge q.minusTwo = edge ((q.x.val : ℚ) / q.den - 2) ((q.y.val : ℚ) / q.den) := by
  unfold Coordinates.realEdge Coordinates.minusTwo
  congr 1
  simp only [Z.val_sub, Z.val_nat, Int.cast_sub, Int.cast_natCast, cast_natMul, Nat.cast_ofNat]
  field_simp [(divNat_pos h).ne'] <;> ring

private theorem sumIdx_congr (n : Nat) (f g : Nat → QI)
    (h : ∀ j < n, f j = g j) : QI.sumIdx n f = QI.sumIdx n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [QI.sumIdx, QI.sumIdx, h n (Nat.lt_succ_self n),
      ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]

private theorem pinned_sum (q : Coordinates) (p : Nat → EV) (k : EV → QI)
    (h : ∀ j ≤ 32, q.realEdge (q.pinned j) = p j) :
    QI.sumIdx 32 (massTerm true (fun j => ConfigData.pinnedMassUnits.getD j 0)
      (fun j => k (q.realEdge (q.pinned j)))) =
    QI.sumIdx 32 (fun j => QI.smul (ρpq j) (QI.sub (k (p j)) (k (p (j + 1))))) := by
  apply sumIdx_congr
  intro j hj
  simp only [massTerm, directedDiffQ, Bool.cond_true, h j (by omega), h (j + 1) (by omega)]
  rfl

private theorem frequency_sum (q : Coordinates) (p : Nat → EV) (k : EV → QI)
    (h : ∀ j ≤ 160, q.realEdge (q.frequency j) = p j) :
    QI.sumIdx 160 (massTerm false (fun j => ConfigData.frequencyMassUnits.getD j 0)
      (fun j => k (q.realEdge (q.frequency j)))) =
    QI.sumIdx 160 (fun j => QI.smul (ρfq j) (QI.sub (k (p (j + 1))) (k (p j)))) := by
  apply sumIdx_congr
  intro j hj
  simp only [massTerm, directedDiffQ, Bool.cond_false, h j (by omega), h (j + 1) (by omega)]
  rfl

private theorem valueDen_pos (q : Coordinates) (t : ValueTables) (e : EdgeInputs) (f : FourierTicks)
    (hq : 0 < q.den) : 0 < (valuesOf q t e f).1.den ∧ 0 < (valuesOf q t e f).2.den := by
  have hg : 0 < grid := by decide
  have hm : 0 < massDen := by decide
  have htwo : 0 < twiceGrid := by decide
  have hlin : 0 < (weightLogTwo q.x q.den).den := Nat.mul_pos hq (by decide)
  have hlin' : 0 < (weightLogTwo q.xp q.den).den := Nat.mul_pos hq (by decide)
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg hm) hlin) (by decide))
      (Nat.mul_pos (Nat.mul_pos hm hg) hg),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq htwo) hm) hlin') Nat.one_pos) hg⟩

theorem valuesOf_val (c s : Z) (d : Nat) (hd : 0 < d) (t : ValueTables) (ht : t.Sound)
    (w : ValueWitness) (h : let q := Coordinates.ofCircle c s d; valueWitnessOK q (edgeInputs q t w) w = true) :
    let q := Coordinates.ofCircle c s d
    let e := edgeInputs q t w
    let v := valuesOf q t e (runFourier c s d t.coeffs)
    (0 < v.1.den ∧ 0 < v.2.den) ∧
      (v.1.decode, v.2.decode) = WDI ((c.val : ℚ) / d) ((s.val : ℚ) / d) := by
  let q := Coordinates.ofCircle c s d
  let e := edgeInputs q t w
  let f := runFourier c s d t.coeffs
  let X := (q.x.val : ℚ) / q.den
  let Y := (q.y.val : ℚ) / q.den
  let XP := (q.xp.val : ℚ) / q.den
  let YP := (q.yp.val : ℚ) / q.den
  let pe := pEdges X Y
  let fe := fEdges X Y
  have hq : 0 < q.den := positiveCoordinates c s d hd
  have hp (j : Nat) (hj : j ≤ 32) : q.realEdge (q.pinned j) = pe.getD j dflt := by
    rw [pEdges_get _ _ hj]
    exact pinned_eq c s d j hd
  have hf (j : Nat) (hj : j ≤ 160) : q.realEdge (q.frequency j) = fe.getD j dflt := by
    rw [fEdges_get _ _ hj]
    exact frequency_eq c s d j hd
  rcases ht with ⟨hpm, hpl, hfm, hfl, hcl, hcv, hlog⟩
  have H : e.p.2.ok = true ∧ e.f.2.ok = true ∧ edgeOK q.x q.y q.den w.atZero = true ∧
      edgeOK q.minusTwo q.y q.den w.atMinusTwo = true := by
    simpa only [valueWitnessOK, Bool.and_eq_true, and_assoc] using h
  obtain ⟨hp0, hpn, hpw, hpd⟩ := runWalk_spec q q.pinned true hq t.pinnedMass w.pinned H.1
  obtain ⟨hf0, _, hfw, hfd⟩ := runWalk_spec q q.frequency false hq t.frequencyMass w.frequency H.2.1
  have h0 : e.e0.decode = edge X Y := q.edge_val _ _ H.2.2.1
  have h2 : e.e2.decode = edge (X - 2) Y := (q.edge_val _ _ H.2.2.2).trans (edgeMinusTwo_eq q hq)
  rw [hpl] at hpn
  rw [hpl, hpm, pinned_sum q _ EV.g hp, ← hpm] at hpw
  rw [hpl, hpm, pinned_sum q _ q.realDeriv hp, ← hpm] at hpd
  rw [hfl, hfm, frequency_sum q _ EV.g hf, ← hfm] at hfw
  rw [hfl, hfm, frequency_sum q _ q.realDeriv hf, ← hfm] at hfd
  have hp0' : e.p.1.decode = pe.getD 0 dflt := hp0.trans (hp 0 (by decide))
  have hpn' : e.p.2.last.decode = pe.getD 32 dflt := hpn.trans (hp 32 (by decide))
  have hf0' : e.f.1.decode = fe.getD 0 dflt := hf0.trans (hf 0 (by decide))
  have hF := runFourier_val c s d hd t.coeffs hcl hcv
  have hg : 0 < grid := by decide
  have hconst : 0 < constantDen := by decide
  have hm : 0 < massDen := by decide
  have htwo : 0 < twiceGrid := by decide
  have hlin : 0 < (weightLogTwo q.x q.den).den := Nat.mul_pos hq hconst
  have hlin' : 0 < (weightLogTwo q.xp q.den).den := Nat.mul_pos hq hconst
  refine ⟨valueDen_pos q t e f hq, ?_⟩
  change ((valuesOf q t e f).1.decode, (valuesOf q t e f).2.decode) = _
  have hxp : XP = -(12783 / 10000) * ((s.val : ℚ) / d) := decode_xp c s d hd
  have hyp : YP = 229 / 200 * ((c.val : ℚ) / d) := decode_yp c s d hd
  have hx : X = ellXq ((c.val : ℚ) / d) := decode_x c s d hd
  have hy : Y = ellYq ((s.val : ℚ) / d) := decode_y c s d hd
  have hvpos : ∀ p0 pn f0 z0 z2 ps fs : TickInterval,
      0 < (segmentTicks p0 pn f0 z0 z2 ps fs grid (weightLogTwo q.x q.den) valueConstant).den :=
    fun _ _ _ _ _ _ _ => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg hm) hlin) (by decide)
  have hdpos : ∀ p0 pn f0 z0 z2 ps fs : TickInterval,
      0 < (segmentTicks p0 pn f0 z0 z2 ps fs (Nat.mul q.den twiceGrid)
        (weightLogTwo q.xp q.den) ⟨zero, 1⟩).den :=
    fun _ _ _ _ _ _ _ => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq htwo) hm) hlin') Nat.one_pos
  have hmlc : (massLog t).decode = MLC := massLog_val t ⟨hpm,hpl,hfm,hfl,hcl,hcv,hlog⟩
  have heq (raw : EdgeTicks) (original : EV) (he : raw.decode = original) :
      (edgeDerivativeTicks q.xp q.yp raw).decode (Nat.mul q.den twiceGrid) = q.realDeriv original := by
    rw [edgeDerivativeTicks_val _ _ _ _ hq, ← he]
    rfl
  have hpg : e.p.1.g.decode grid = (pe.getD 0 dflt).g := congrArg EV.g hp0'
  have hpng : e.p.2.last.g.decode grid = (pe.getD 32 dflt).g := congrArg EV.g hpn'
  have hfg : e.f.1.g.decode grid = (fe.getD 0 dflt).g := congrArg EV.g hf0'
  have h0g : e.e0.g.decode grid = (edge X Y).g := congrArg EV.g h0
  have h2g : e.e2.g.decode grid = (edge (X - 2) Y).g := congrArg EV.g h2
  have hpwd : e.p.2.w.decode (Nat.mul grid massDen) =
      QI.sumIdx 32 (fun j => QI.smul (ρpq j) (QI.sub (pe.getD j dflt).g (pe.getD (j + 1) dflt).g)) := by
    exact (congrArg (fun d => e.p.2.w.decode d) (Nat.mul_comm grid massDen)).trans hpw
  have hfwd : e.f.2.w.decode (Nat.mul grid massDen) =
      QI.sumIdx 160 (fun j => QI.smul (ρfq j) (QI.sub (fe.getD (j + 1) dflt).g (fe.getD j dflt).g)) := by
    exact (congrArg (fun d => e.f.2.w.decode d) (Nat.mul_comm grid massDen)).trans hfw
  have hpdd : e.p.2.d.decode (Nat.mul (Nat.mul q.den twiceGrid) massDen) =
      QI.sumIdx 32 (fun j => QI.smul (ρpq j) (QI.sub (q.realDeriv (pe.getD j dflt)) (q.realDeriv (pe.getD (j + 1) dflt)))) := by
    exact (congrArg (fun d => e.p.2.d.decode d) (Nat.mul_comm (Nat.mul q.den twiceGrid) massDen)).trans hpd
  have hfdd : e.f.2.d.decode (Nat.mul (Nat.mul q.den twiceGrid) massDen) =
      QI.sumIdx 160 (fun j => QI.smul (ρfq j) (QI.sub (q.realDeriv (fe.getD (j + 1) dflt)) (q.realDeriv (fe.getD j dflt)))) := by
    exact (congrArg (fun d => e.f.2.d.decode d) (Nat.mul_comm (Nat.mul q.den twiceGrid) massDen)).trans hfd
  have hz : (ScaledInterval.mk zero 1).decode = QI.pt 0 := zero_val _
  have hvfour : f.v.decode grid = (fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) 48).v := congrArg FS.v hF
  have hdfour : f.d.decode grid = (fstate ((c.val : ℚ) / d) ((s.val : ℚ) / d) 48).d := congrArg FS.d hF
  have hder_pos : 0 < Nat.mul q.den twiceGrid := Nat.mul_pos hq htwo
  dsimp only [valuesOf]
  rw [ScaledInterval.sub_val (hvpos _ _ _ _ _ _ _) (Nat.mul_pos (Nat.mul_pos hm hg) hg),
    ScaledInterval.sub_val (hdpos _ _ _ _ _ _ _) hg, ScaledInterval.twice_val, ScaledInterval.twice_val,
    ScaledInterval.sub_val (Nat.mul_pos hm hg) hg, hmlc,
    segment_val _ _ _ _ _ _ _ _ _ _ hg hlin (by decide),
    segment_val _ _ _ _ _ _ _ _ _ _ hder_pos hlin' Nat.one_pos,
    hpg, hpng, hfg, h0g, h2g, hpwd, hfwd, hpdd, hfdd, heq _ _ hp0', heq _ _ hpn', heq _ _ hf0',
    heq _ _ h0, heq _ _ h2, weightLogTwo_val _ hq, weightLogTwo_val _ hq, valueConstant_val, hz]
  change (QI.sub _ (QI.smul 2 (QI.sub MLC (f.v.decode grid))), QI.sub _ (QI.smul 2 (f.d.decode grid))) = _
  rw [hvfour, hdfour, WDI]
  dsimp only [WIcore, DIcore, segCombI]
  simp only [← hx, ← hy, ← hxp, ← hyp, Coordinates.realDeriv, X, Y, XP, YP, pe, fe]

end Li2Lean.P0.CA.Contour.NatCheck
end
