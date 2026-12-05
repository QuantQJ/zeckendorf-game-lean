import HarmonicCollapse

/-!
# Universal Harmonic Encoding

Every finite combination of powers of the golden ratio with natural-number multiplicities
(in particular every natural number) has exactly one representation as a sum of distinct powers
of `φ` with no two adjacent exponents.

This is Bergman's base-`φ` representation (1957).
Existence uses the identity `φ^m = φ^(m-1) + φ^(m-2)` to make room for a repeated digit;
uniqueness is `PhiCollapsed.eq_of_phiValue_eq` from `HarmonicCollapse`.
-/

namespace Constant.HarmonicCollapse

open Finset Real

/-- A real number is encodable when it is a finite sum of distinct integer powers of `φ`. -/
def Encodable (x : ℝ) : Prop := ∃ s : Finset ℤ, phiValue s = x

theorem phiValue_empty : phiValue ∅ = 0 := by simp [phiValue]

theorem phiValue_union {s t : Finset ℤ} (h : Disjoint s t) :
    phiValue (s ∪ t) = phiValue s + phiValue t := by
  unfold phiValue; exact sum_union h

theorem goldenRatio_zpow_split (m : ℤ) :
    goldenRatio ^ m = goldenRatio ^ (m - 1) + goldenRatio ^ (m - 2) := by
  have hφ : (goldenRatio : ℝ) ≠ 0 := goldenRatio_ne_zero
  have h1 : goldenRatio ^ m = goldenRatio ^ (m - 2) * goldenRatio ^ (2 : ℤ) := by
    rw [← zpow_add₀ hφ]; congr 1; ring
  have h2 : goldenRatio ^ (m - 1) = goldenRatio ^ (m - 2) * goldenRatio := by
    rw [← zpow_add_one₀ hφ]; congr 1; ring
  rw [h1, h2, zpow_two, ← sq, goldenRatio_sq]; ring

/-- An encodable number has a collapsed representation. -/
theorem Encodable.exists_collapsed {x : ℝ} (h : Encodable x) :
    ∃ s, PhiCollapsed s ∧ phiValue s = x := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, ht, hc⟩ := exists_phiCollapsed s
  exact ⟨t, hc, phiValue_eq_of_reflTransGen ht⟩

/-- Room for one more digit: beside a collapsed state `s`, the power `φ^m` can be written with
distinct positions that avoid `s`. -/
theorem exists_disjoint_of_collapsed {s : Finset ℤ} (hs : PhiCollapsed s) (m : ℤ) :
    ∃ A : Finset ℤ, Disjoint A s ∧ (∀ a ∈ A, a ≤ m) ∧ phiValue A = goldenRatio ^ m := by
  induction' hn : (s.filter (· ≤ m)).card using Nat.strong_induction_on with n ih generalizing m
  by_cases hm : m ∈ s
  · have hm1 : m - 1 ∉ s := fun h => by
      have := hs (m - 1) h
      rw [sub_add_cancel] at this
      exact this hm
    have hlt : (s.filter (· ≤ m - 2)).card < n := by
      rw [← hn]
      apply card_lt_card
      refine ⟨fun a ha => ?_, fun hsub => ?_⟩
      · rw [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
      · have := hsub (mem_filter.2 ⟨hm, le_refl m⟩)
        rw [mem_filter] at this; omega
    obtain ⟨A, hd, hle, hv⟩ := ih _ hlt (m - 2) rfl
    have hA : m - 1 ∉ A := fun h => by have := hle _ h; omega
    refine ⟨insert (m - 1) A, ?_, ?_, ?_⟩
    · rw [disjoint_insert_left]; exact ⟨hm1, hd⟩
    · intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · omega
      · have := hle a ha; omega
    · unfold phiValue at hv ⊢
      rw [sum_insert hA, hv]; exact (goldenRatio_zpow_split m).symm
  · refine ⟨{m}, ?_, ?_, ?_⟩
    · rw [disjoint_singleton_left]; exact hm
    · intro a ha; rw [mem_singleton] at ha; omega
    · simp [phiValue]

/-- Adding one power of `φ` keeps a number encodable. -/
theorem Encodable.add_zpow {x : ℝ} (h : Encodable x) (m : ℤ) : Encodable (x + goldenRatio ^ m) := by
  obtain ⟨s, hs, rfl⟩ := h.exists_collapsed
  obtain ⟨A, hd, -, hv⟩ := exists_disjoint_of_collapsed hs m
  exact ⟨s ∪ A, by rw [phiValue_union hd.symm, hv]⟩

theorem encodable_zero : Encodable 0 := ⟨∅, phiValue_empty⟩

/-- Encodable numbers are closed under addition. -/
theorem Encodable.add {x y : ℝ} (hx : Encodable x) (hy : Encodable y) : Encodable (x + y) := by
  obtain ⟨t, rfl⟩ := hy
  induction t using Finset.induction_on with
  | empty => simpa [phiValue_empty] using hx
  | insert a t ha ih =>
    have : x + phiValue (insert a t) = x + phiValue t + goldenRatio ^ a := by
      unfold phiValue; rw [sum_insert ha]; ring
    rw [this]; exact ih.add_zpow a

theorem encodable_zpow (m : ℤ) : Encodable (goldenRatio ^ m) := by
  simpa using encodable_zero.add_zpow m

/-- Every natural number is encodable (Bergman). -/
theorem encodable_natCast (n : ℕ) : Encodable (n : ℝ) := by
  induction n with
  | zero => simpa using encodable_zero
  | succ n ih => simpa using ih.add_zpow 0

theorem Encodable.nsmul {x : ℝ} (hx : Encodable x) (n : ℕ) : Encodable (n * x) := by
  induction n with
  | zero => simpa using encodable_zero
  | succ n ih => rw [Nat.cast_succ, add_one_mul]; exact ih.add hx

/-- A finite combination of powers of `φ` with natural multiplicities is encodable. -/
theorem encodable_sum (c : ℤ →₀ ℕ) : Encodable (c.sum fun k n => (n : ℝ) * goldenRatio ^ k) := by
  induction c using Finsupp.induction with
  | zero => simpa using encodable_zero
  | single_add k n c hk hn ih =>
    rw [Finsupp.sum_add_index' (by simp) (by intro k a b; push_cast; ring), Finsupp.sum_single_index (by simp)]
    exact ((encodable_zpow k).nsmul n).add ih

/-- **Universal harmonic encoding.** An encodable number has exactly one collapsed encoding. -/
theorem Encodable.existsUnique {x : ℝ} (h : Encodable x) :
    ∃! s, PhiCollapsed s ∧ phiValue s = x := by
  obtain ⟨s, hs, hv⟩ := h.exists_collapsed
  exact ⟨s, ⟨hs, hv⟩, fun t ⟨ht, hvt⟩ => ht.eq_of_phiValue_eq hs (hvt.trans hv.symm)⟩

/-- Every natural number has exactly one collapsed base-`φ` encoding. -/
theorem existsUnique_encoding_natCast (n : ℕ) :
    ∃! s, PhiCollapsed s ∧ phiValue s = (n : ℝ) := (encodable_natCast n).existsUnique

/-- Every finite combination of powers of `φ` with natural multiplicities has exactly one
collapsed encoding. -/
theorem existsUnique_encoding_sum (c : ℤ →₀ ℕ) :
    ∃! s, PhiCollapsed s ∧ phiValue s = c.sum fun k n => (n : ℝ) * goldenRatio ^ k :=
  (encodable_sum c).existsUnique

end Constant.HarmonicCollapse

section Audit
open Constant.HarmonicCollapse
#print axioms existsUnique_encoding_natCast
#print axioms existsUnique_encoding_sum
#print axioms Encodable.add
end Audit
