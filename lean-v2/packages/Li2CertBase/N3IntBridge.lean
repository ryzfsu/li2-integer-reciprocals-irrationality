module

public import Mathlib

@[expose] public section

namespace Li2Lean.P0.Q11Data.N3

def frac (a b : Int) : Rat := (a : Rat) / (b : Rat)

private theorem nz (b : Int) (h : b ≠ 0) : (b : Rat) ≠ 0 := by exact_mod_cast h

theorem eq {a b c d : Int} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : frac a b = frac c d := by
  unfold frac
  apply (div_eq_div_iff (nz b hb) (nz d hd)).2
  exact_mod_cast h

theorem lt {a b c d : Int} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : frac a b < frac c d := by
  unfold frac
  have hb' : (0 : Rat) < (b : Rat) := by exact_mod_cast hb
  have hd' : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  exact (div_lt_div_iff₀ hb' hd').2 (by exact_mod_cast h)

theorem le {a b c d : Int} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : frac a b ≤ frac c d := by
  unfold frac
  have hb' : (0 : Rat) < (b : Rat) := by exact_mod_cast hb
  have hd' : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  exact (div_le_div_iff₀ hb' hd').2 (by exact_mod_cast h)

theorem add {a b c d e f : Int} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : (a * d + c * b) * f = e * b * d) : frac a b + frac c d = frac e f := by
  unfold frac
  have h' : ((a : Rat) * d + (c : Rat) * b) * f = (e : Rat) * b * d := by exact_mod_cast h
  field_simp [nz b hb, nz d hd, nz f hf]
  linear_combination h'

theorem sub {a b c d e f : Int} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : (a * d - c * b) * f = e * b * d) : frac a b - frac c d = frac e f := by
  unfold frac
  have h' : ((a : Rat) * d - (c : Rat) * b) * f = (e : Rat) * b * d := by exact_mod_cast h
  field_simp [nz b hb, nz d hd, nz f hf]
  linear_combination h'

theorem mul {a b c d e f : Int} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : a * c * f = e * b * d) : frac a b * frac c d = frac e f := by
  unfold frac
  have h' : (a : Rat) * c * f = (e : Rat) * b * d := by exact_mod_cast h
  field_simp [nz b hb, nz d hd, nz f hf]
  linear_combination h'

theorem div {a b c d e f : Int} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : a * d * f = e * b * c) : frac a b / frac c d = frac e f := by
  unfold frac
  have h' : (a : Rat) * d * f = (e : Rat) * b * c := by exact_mod_cast h
  field_simp [nz b hb, nz c hc, nz d hd, nz f hf]
  linear_combination h'

theorem neg (a b : Int) : -(frac a b) = frac (-a) b := by simp [frac, neg_div]

theorem ofInt (a : Int) : (a : Rat) = frac a 1 := by simp [frac]

theorem square {a b e f : Int} (hb : b ≠ 0) (hf : f ≠ 0)
    (h : a * a * f = e * b * b) : frac a b ^ 2 = frac e f := by
  rw [pow_two]
  exact mul hb hb hf h

theorem log2 {x j : Nat} (hl : 2 ^ j ≤ x) (hu : x < 2 ^ (j + 1)) : Nat.log2 x = j := by
  have hx : 0 < x := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : Nat)) _) hl
  rw [Nat.log2_eq_log_two]
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < (2 : Nat)) (Nat.ne_of_gt hx)).2 hu))
    ((Nat.le_log_iff_pow_le (by decide : 1 < (2 : Nat)) (Nat.ne_of_gt hx)).2 hl)

theorem canonical {q : Rat} {a : Int} {b : Nat}
    (hnz : b ≠ 0) (s t : Int) (hbez : s * a + t * (b : Int) = 1)
    (h : q = frac a b) : q.num = a ∧ q.den = b := by
  have hc : Nat.gcd a.natAbs b = 1 :=
    (Int.isCoprime_iff_gcd_eq_one).1 ⟨s, t, hbez⟩
  have he : q = Rat.mk' a b hnz hc := by
    rw [h, frac, Int.cast_natCast, ← Rat.mkRat_eq_div a b,
      ← Rat.normalize_eq_mkRat hnz, Rat.normalize_eq_mk' a b hnz hc]
  rw [he]
  exact ⟨rfl, rfl⟩

theorem floor_mul {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hb : 0 < b) (h : x = frac a b)
    (hlo : m * (b : Int) ≤ a * 1099511627776)
    (hhi : a * 1099511627776 < (m + 1) * (b : Int)) :
    ⌊x * (1099511627776 : Rat)⌋ = m := by
  have hp : (0 : Int) < b := by exact_mod_cast hb
  have he : x * (1099511627776 : Rat) = ((a * 1099511627776 : Int) : Rat) / (b : Rat) := by
    rw [h, frac, Int.cast_mul, Int.cast_natCast]
    ring
  rw [he, Rat.floor_intCast_div_natCast]
  apply (Int.ediv_eq_iff_of_pos hp).2
  refine ⟨hlo, ?_⟩
  simpa only [Int.add_mul, Int.one_mul] using hhi

end Li2Lean.P0.Q11Data.N3
