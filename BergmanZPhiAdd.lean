import BergmanZPhi

/-!
# Addition in `ℤ[φ]` and collapsed digit sets

For collapsed digit sets `s`, `t`, `u` with coefficient pairs `(a, b)`, `(c, d)`, `(e, f)`:
the pair of `u` is `(a + c, b + d)` exactly when `u` is the collapsed encoding of the digit
multiset `s + t` (positions counted with multiplicity), in the sense of
`existsUnique_encoding_sum` from `HarmonicEncoding`.  When `s` and `t` are disjoint this is the
same as `u` being reached from `s ∪ t` by collapse steps `011 → 100`.
-/

namespace Constant.HarmonicCollapse

open Finset Real

/-- The digit multiplicities of a digit set: `1` at each position of `s`. -/
noncomputable def digits (s : Finset ℤ) : ℤ →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

theorem digits_sum (s : Finset ℤ) :
    (digits s).sum (fun k n => (n : ℝ) * goldenRatio ^ k) = phiValue s := by
  unfold digits phiValue
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intro k a b; push_cast; ring)]
  exact sum_congr rfl fun i _ => by rw [Finsupp.sum_single_index (by simp)]; simp

/-- The value of the digit multiset `s + t` is the sum of the values. -/
theorem digits_add_sum (s t : Finset ℤ) :
    (digits s + digits t).sum (fun k n => (n : ℝ) * goldenRatio ^ k) =
      phiValue s + phiValue t := by
  rw [Finsupp.sum_add_index' (by simp) (by intro k a b; push_cast; ring), digits_sum, digits_sum]

/-- The pair of `u` is the sum of the pairs of `s` and `t` exactly when
`phiValue u = phiValue s + phiValue t`. -/
theorem collapsedEquivZPhiNonneg_add_iff_phiValue (s t u : {s : Finset ℤ // PhiCollapsed s}) :
    (collapsedEquivZPhiNonneg u).1 =
        (collapsedEquivZPhiNonneg s).1 + (collapsedEquivZPhiNonneg t).1 ↔
      phiValue u.1 = phiValue s.1 + phiValue t.1 := by
  rw [collapsedEquivZPhiNonneg_apply s, collapsedEquivZPhiNonneg_apply t,
    collapsedEquivZPhiNonneg_apply u]
  constructor
  · intro h
    rw [h, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  · intro h
    have h' : (((collapsedEquivZPhiNonneg u).1.1 : ℤ) : ℝ) +
        ((collapsedEquivZPhiNonneg u).1.2 : ℤ) * goldenRatio =
        (((collapsedEquivZPhiNonneg s).1.1 + (collapsedEquivZPhiNonneg t).1.1 : ℤ) : ℝ) +
        (((collapsedEquivZPhiNonneg s).1.2 + (collapsedEquivZPhiNonneg t).1.2 : ℤ) : ℝ) *
          goldenRatio := by
      rw [h]
      push_cast
      ring
    obtain ⟨h1, h2⟩ := int_coeff_unique h'
    exact Prod.ext h1 h2

/-- **B4 (multiplicity form).**  The pair of `u` is the sum of the pairs of `s` and `t` exactly
when `u` is the collapsed encoding of the digit multiset `s + t`, i.e. of
`∑ k, (digits s + digits t) k * φ ^ k`. -/
theorem collapsedEquivZPhiNonneg_add_iff (s t u : {s : Finset ℤ // PhiCollapsed s}) :
    (collapsedEquivZPhiNonneg u).1 =
        (collapsedEquivZPhiNonneg s).1 + (collapsedEquivZPhiNonneg t).1 ↔
      phiValue u.1 = (digits s.1 + digits t.1).sum (fun k n => (n : ℝ) * goldenRatio ^ k) := by
  rw [digits_add_sum]
  exact collapsedEquivZPhiNonneg_add_iff_phiValue s t u

/-- **B4 (existence and uniqueness of the sum).**  For collapsed `s`, `t` there is exactly one
collapsed `u` whose pair is the sum of the pairs of `s` and `t`. -/
theorem existsUnique_collapsedEquivZPhiNonneg_add (s t : {s : Finset ℤ // PhiCollapsed s}) :
    ∃! u : {s : Finset ℤ // PhiCollapsed s},
      (collapsedEquivZPhiNonneg u).1 =
        (collapsedEquivZPhiNonneg s).1 + (collapsedEquivZPhiNonneg t).1 := by
  obtain ⟨u, ⟨hu, hv⟩, huniq⟩ := existsUnique_encoding_sum (digits s.1 + digits t.1)
  refine ⟨⟨u, hu⟩, (collapsedEquivZPhiNonneg_add_iff s t ⟨u, hu⟩).2 hv, fun w hw => ?_⟩
  exact Subtype.ext (huniq w.1 ⟨w.2, (collapsedEquivZPhiNonneg_add_iff s t w).1 hw⟩)

/-- **B4 (rewriting form, disjoint case).**  If `s` and `t` are disjoint, the pair of `u` is the
sum of the pairs of `s` and `t` exactly when `u` is reached from `s ∪ t` by collapse steps. -/
theorem collapsedEquivZPhiNonneg_add_iff_of_disjoint (s t u : {s : Finset ℤ // PhiCollapsed s})
    (h : Disjoint s.1 t.1) :
    (collapsedEquivZPhiNonneg u).1 =
        (collapsedEquivZPhiNonneg s).1 + (collapsedEquivZPhiNonneg t).1 ↔
      Relation.ReflTransGen PhiStep (s.1 ∪ t.1) u.1 := by
  rw [collapsedEquivZPhiNonneg_add_iff_phiValue, ← phiValue_union h]
  constructor
  · intro hv
    obtain ⟨w, hw, hc⟩ := exists_phiCollapsed (s.1 ∪ t.1)
    have : u.1 = w := u.2.eq_of_phiValue_eq hc (hv.trans (phiValue_eq_of_reflTransGen hw).symm)
    rw [this]
    exact hw
  · exact phiValue_eq_of_reflTransGen

end Constant.HarmonicCollapse
