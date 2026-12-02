module

public import N3IntBridge
public import Li2Lean.Kit.RationalTangent

public section

namespace Li2Lean.P0.Q11Data.N3

theorem cos_eq_frac {a d e f : Int} (hd : 0 < d) (hf : 0 < f)
    (hq : 0 < d * d + a * a)
    (h : (d * d - a * a) * f = e * (d * d + a * a)) :
    ContourKit.weierstrassCos (frac a d) = frac e f := by
  have hd' : (d : Rat) ≠ 0 := by exact_mod_cast ne_of_gt hd
  have hq' : (d : Rat) * d + (a : Rat) * a ≠ 0 := by exact_mod_cast ne_of_gt hq
  calc
    _ = frac (d * d - a * a) (d * d + a * a) := by
      unfold ContourKit.weierstrassCos frac
      push_cast
      rw [div_eq_div_iff (ne_of_gt (ContourKit.weierstrass_den_pos _)) hq']
      field_simp [hd'] <;> ring
    _ = _ := N3.eq (ne_of_gt hq) (ne_of_gt hf) h

theorem sin_eq_frac {a d e f : Int} (hd : 0 < d) (hf : 0 < f)
    (hq : 0 < d * d + a * a)
    (h : 2 * a * d * f = e * (d * d + a * a)) :
    ContourKit.weierstrassSin (frac a d) = frac e f := by
  have hd' : (d : Rat) ≠ 0 := by exact_mod_cast ne_of_gt hd
  have hq' : (d : Rat) * d + (a : Rat) * a ≠ 0 := by exact_mod_cast ne_of_gt hq
  calc
    _ = frac (2 * a * d) (d * d + a * a) := by
      unfold ContourKit.weierstrassSin frac
      push_cast
      rw [div_eq_div_iff (ne_of_gt (ContourKit.weierstrass_den_pos _)) hq']
      field_simp [hd'] <;> ring
    _ = _ := N3.eq (ne_of_gt hq) (ne_of_gt hf) h

end Li2Lean.P0.Q11Data.N3
