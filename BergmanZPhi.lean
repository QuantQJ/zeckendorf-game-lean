import HarmonicEncoding

/-!
# Bergman's theorem for `ℤ[φ]`

For integers `a`, `b` with `0 ≤ a + b φ` there is exactly one finite set `s ⊂ ℤ` with no two
adjacent elements and `∑ i ∈ s, φ ^ i = a + b φ`.  Conversely every finite set of exponents has
a value of this form.  Collapsed digit sets are therefore in bijection with the non-negative
elements of `ℤ[φ]`, written as pairs `(a, b)`.

Existence reduces to `Encodable.add`, `encodable_natCast`, `encodable_zpow`, `Encodable.nsmul`
from `HarmonicEncoding`; uniqueness is `PhiCollapsed.eq_of_phiValue_eq` from `HarmonicCollapse`.
-/

namespace Constant.HarmonicCollapse

open Finset Real

/-! ## Shifting positions -/

/-- Shifting every position by `k` multiplies the value by `φ ^ k`. -/
theorem phiValue_image_add (s : Finset ℤ) (k : ℤ) :
    phiValue (s.image (· + k)) = phiValue s * goldenRatio ^ k := by
  unfold phiValue
  rw [sum_image (fun i _ j _ h => add_right_cancel h), sum_mul]
  exact sum_congr rfl fun i _ => zpow_add₀ goldenRatio_ne_zero i k

/-- Encodable numbers are closed under multiplication by powers of `φ`. -/
theorem Encodable.mul_zpow {x : ℝ} (h : Encodable x) (k : ℤ) :
    Encodable (x * goldenRatio ^ k) := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, phiValue_image_add s k⟩

/-- If `x φ` is encodable then so is `x`. -/
theorem Encodable.of_mul_goldenRatio {x : ℝ} (h : Encodable (x * goldenRatio)) : Encodable x := by
  have h' := h.mul_zpow (-1)
  rwa [zpow_neg_one, mul_inv_cancel_right₀ goldenRatio_ne_zero] at h'

/-! ## Arithmetic of `a + b φ` -/

/-- `(a + b φ) φ = b + (a + b) φ`. -/
theorem int_add_mul_goldenRatio_mul (a b : ℤ) :
    ((a : ℝ) + b * goldenRatio) * goldenRatio = (b : ℝ) + ((a + b : ℤ) : ℝ) * goldenRatio := by
  push_cast
  linear_combination (b : ℝ) * goldenRatio_sq

/-- `a + b φ` determines the integers `a` and `b`. -/
theorem int_coeff_unique {a b c d : ℤ}
    (h : (a : ℝ) + b * goldenRatio = c + d * goldenRatio) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    have hne' : ((b : ℝ) - d) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    have hφ : goldenRatio = ((c : ℝ) - a) / ((b : ℝ) - d) := by
      rw [eq_div_iff hne']
      linarith
    exact goldenRatio_irrational ⟨((c : ℚ) - a) / ((b : ℚ) - d), by rw [hφ]; push_cast; rfl⟩
  subst hbd
  refine ⟨?_, rfl⟩
  have : (a : ℝ) = c := by linarith
  exact_mod_cast this

/-! ## B1. Existence -/

/-- `a + b φ` with `a, b ≥ 0` is encodable. -/
theorem encodable_of_nonneg_coeffs {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Encodable ((a : ℝ) + b * goldenRatio) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have h := (encodable_natCast m).add ((encodable_zpow 1).nsmul n)
  simpa using h

/-- Every non-negative element `a + b φ` of `ℤ[φ]` is a finite sum of distinct integer powers
of `φ`. -/
theorem encodable_int_add_int_mul_goldenRatio (a b : ℤ) (h : 0 ≤ (a : ℝ) + b * goldenRatio) :
    Encodable ((a : ℝ) + b * goldenRatio) := by
  induction' hn : a.natAbs + b.natAbs using Nat.strong_induction_on with n ih generalizing a b
  have hφ1 : (1 : ℝ) < goldenRatio := one_lt_goldenRatio
  have hmul := int_add_mul_goldenRatio_mul a b
  have hnn : 0 ≤ (b : ℝ) + ((a + b : ℤ) : ℝ) * goldenRatio := by
    rw [← hmul]
    exact mul_nonneg h goldenRatio_pos.le
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · exact encodable_of_nonneg_coeffs hab.1 hab.2
  · apply Encodable.of_mul_goldenRatio
    rw [hmul]
    by_cases ha : 0 ≤ a
    · have hb : b < 0 := not_le.1 fun hb => hab ⟨ha, hb⟩
      have hsum : 0 ≤ a + b := by
        have hb' : (b : ℝ) < 0 := by exact_mod_cast hb
        have : (0 : ℝ) ≤ (a : ℝ) + b := by
          nlinarith [mul_pos (neg_pos.2 hb') (sub_pos.2 hφ1)]
        exact_mod_cast this
      exact ih _ (by omega) b (a + b) hnn rfl
    · have ha' : a < 0 := not_le.1 ha
      have hb : 0 < b := by
        by_contra hb
        have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hb
        have ha'' : (a : ℝ) < 0 := by exact_mod_cast ha'
        nlinarith [mul_nonneg (neg_nonneg.2 hb') goldenRatio_pos.le]
      by_cases hsum : 0 ≤ a + b
      · exact encodable_of_nonneg_coeffs hb.le hsum
      · exact ih _ (by omega) b (a + b) hnn rfl

theorem phiCollapsed_empty : PhiCollapsed ∅ := fun k hk => absurd hk (notMem_empty k)

/-- **B1 (existence).**  For integers `a`, `b` with `0 ≤ a + b φ` there is a finite set of
positions with no two adjacent whose base-`φ` value is `a + b φ`. -/
theorem exists_collapsed_encoding_int (a b : ℤ) (h : 0 ≤ (a : ℝ) + b * goldenRatio) :
    ∃ s : Finset ℤ, PhiCollapsed s ∧ phiValue s = (a : ℝ) + b * goldenRatio :=
  (encodable_int_add_int_mul_goldenRatio a b h).exists_collapsed

/-! ## B2. Uniqueness -/

/-- **B2 (Bergman's theorem for `ℤ[φ]`).**  For integers `a`, `b` with `0 ≤ a + b φ` there is
exactly one finite set of positions with no two adjacent whose base-`φ` value is `a + b φ`. -/
theorem existsUnique_encoding_int (a b : ℤ) (h : 0 ≤ (a : ℝ) + b * goldenRatio) :
    ∃! s : Finset ℤ, PhiCollapsed s ∧ phiValue s = (a : ℝ) + b * goldenRatio :=
  (encodable_int_add_int_mul_goldenRatio a b h).existsUnique

/-- A collapsed set with value `0` is empty. -/
theorem PhiCollapsed.eq_empty_of_phiValue_eq_zero {s : Finset ℤ} (hs : PhiCollapsed s)
    (h : phiValue s = 0) : s = ∅ :=
  hs.eq_of_phiValue_eq phiCollapsed_empty (h.trans phiValue_empty.symm)

/-! ## B3. Converse and the bijection -/

/-- Every integer power of `φ` is `a + b φ` for integers `a`, `b`. -/
theorem goldenRatio_zpow_eq_int (i : ℤ) :
    ∃ a b : ℤ, goldenRatio ^ i = (a : ℝ) + b * goldenRatio := by
  induction i using Int.induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨b, a + b, ?_⟩
    rw [zpow_add_one₀ goldenRatio_ne_zero, h, int_add_mul_goldenRatio_mul]
  | pred n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨b - a, a, ?_⟩
    rw [zpow_sub_one₀ goldenRatio_ne_zero, h, mul_inv_eq_iff_eq_mul₀ goldenRatio_ne_zero]
    push_cast
    linear_combination (-(a : ℝ)) * goldenRatio_sq

theorem phiValue_nonneg (s : Finset ℤ) : 0 ≤ phiValue s :=
  sum_nonneg fun i _ => zpow_nonneg goldenRatio_pos.le i

/-- **B3 (converse).**  The value of every finite digit set is a non-negative element
`a + b φ` of `ℤ[φ]`. -/
theorem phiValue_eq_int (s : Finset ℤ) :
    ∃ a b : ℤ, phiValue s = (a : ℝ) + b * goldenRatio ∧ 0 ≤ (a : ℝ) + b * goldenRatio := by
  have key : ∃ a b : ℤ, phiValue s = (a : ℝ) + b * goldenRatio := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp [phiValue_empty]⟩
    | insert i s hi ih =>
      obtain ⟨a, b, h⟩ := ih
      obtain ⟨c, d, hcd⟩ := goldenRatio_zpow_eq_int i
      refine ⟨c + a, d + b, ?_⟩
      unfold phiValue at h ⊢
      rw [sum_insert hi, h, hcd]
      push_cast
      ring
  obtain ⟨a, b, h⟩ := key
  exact ⟨a, b, h, h ▸ phiValue_nonneg s⟩

/-- Characterisation of encodable reals: the non-negative elements of `ℤ[φ]`. -/
theorem encodable_iff (x : ℝ) :
    Encodable x ↔ 0 ≤ x ∧ ∃ a b : ℤ, x = (a : ℝ) + b * goldenRatio := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨a, b, h, -⟩ := phiValue_eq_int s
    exact ⟨phiValue_nonneg s, a, b, h⟩
  · rintro ⟨hx, a, b, rfl⟩
    exact encodable_int_add_int_mul_goldenRatio a b hx

/-- The non-negative elements of `ℤ[φ]`, as pairs `(a, b)` with `0 ≤ a + b φ`.  By
`int_coeff_unique` the pair is determined by the real number `a + b φ`. -/
def ZPhiNonneg : Type := {p : ℤ × ℤ // 0 ≤ (p.1 : ℝ) + p.2 * goldenRatio}

theorem exists_coeffs (s : Finset ℤ) :
    ∃ p : ℤ × ℤ, phiValue s = (p.1 : ℝ) + p.2 * goldenRatio := by
  obtain ⟨a, b, h, -⟩ := phiValue_eq_int s
  exact ⟨(a, b), h⟩

/-- The pair `(a, b)` with `phiValue s = a + b φ`. -/
noncomputable def coeffs (s : Finset ℤ) : ZPhiNonneg :=
  ⟨Classical.choose (exists_coeffs s), by
    rw [← Classical.choose_spec (exists_coeffs s)]
    exact phiValue_nonneg s⟩

theorem phiValue_eq_coeffs (s : Finset ℤ) :
    phiValue s = ((coeffs s).1.1 : ℝ) + (coeffs s).1.2 * goldenRatio :=
  Classical.choose_spec (exists_coeffs s)

/-- `coeffs s` is the only pair `(a, b)` with `phiValue s = a + b φ`. -/
theorem coeffs_eq_iff (s : Finset ℤ) (p : ZPhiNonneg) :
    coeffs s = p ↔ phiValue s = (p.1.1 : ℝ) + p.1.2 * goldenRatio := by
  constructor
  · rintro rfl
    exact phiValue_eq_coeffs s
  · intro h
    obtain ⟨h1, h2⟩ := int_coeff_unique ((phiValue_eq_coeffs s).symm.trans h)
    exact Subtype.ext (Prod.ext h1 h2)

theorem coeffs_bijective :
    Function.Bijective fun s : {s : Finset ℤ // PhiCollapsed s} => coeffs s.1 := by
  constructor
  · intro s t h
    have h' : coeffs s.1 = coeffs t.1 := h
    apply Subtype.ext
    apply s.2.eq_of_phiValue_eq t.2
    rw [phiValue_eq_coeffs s.1, phiValue_eq_coeffs t.1, h']
  · intro p
    obtain ⟨s, hs, hv⟩ := exists_collapsed_encoding_int p.1.1 p.1.2 p.2
    exact ⟨⟨s, hs⟩, (coeffs_eq_iff s p).2 hv⟩

/-- **B3 (bijection).**  Collapsed finite digit sets correspond bijectively to the non-negative
elements of `ℤ[φ]`: `s ↦ (a, b)` with `∑ i ∈ s, φ ^ i = a + b φ`. -/
noncomputable def collapsedEquivZPhiNonneg : {s : Finset ℤ // PhiCollapsed s} ≃ ZPhiNonneg :=
  Equiv.ofBijective (fun s => coeffs s.1) coeffs_bijective

/-- The equivalence sends `s` to the pair `(a, b)` with `phiValue s = a + b φ`. -/
theorem collapsedEquivZPhiNonneg_apply (s : {s : Finset ℤ // PhiCollapsed s}) :
    phiValue s.1 = ((collapsedEquivZPhiNonneg s).1.1 : ℝ) +
      (collapsedEquivZPhiNonneg s).1.2 * goldenRatio :=
  phiValue_eq_coeffs s.1

/-- The inverse sends `(a, b)` to the collapsed digit set of value `a + b φ`. -/
theorem collapsedEquivZPhiNonneg_symm_apply (p : ZPhiNonneg) :
    phiValue (collapsedEquivZPhiNonneg.symm p).1 = (p.1.1 : ℝ) + p.1.2 * goldenRatio := by
  have h := collapsedEquivZPhiNonneg_apply (collapsedEquivZPhiNonneg.symm p)
  rwa [Equiv.apply_symm_apply] at h

/-- The equivalence is characterised by the value: `s ↦ p` exactly when
`phiValue s = p.1 + p.2 φ`. -/
theorem collapsedEquivZPhiNonneg_eq_iff (s : {s : Finset ℤ // PhiCollapsed s}) (p : ZPhiNonneg) :
    collapsedEquivZPhiNonneg s = p ↔ phiValue s.1 = (p.1.1 : ℝ) + p.1.2 * goldenRatio :=
  coeffs_eq_iff s.1 p

end Constant.HarmonicCollapse
