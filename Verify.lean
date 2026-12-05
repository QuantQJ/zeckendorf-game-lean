import Statements
import ZeckendorfWinner
import BergmanZPhiAdd

/-!
# Verification of `Statements.lean`

Part A proves that every definition of `Statements.lean` agrees with the definition of the same
notion in the proof files.  Part B proves every statement of `Statements.lean` from the proof
files; each proof is followed by `#print axioms`.
-/

namespace Verify

open Constant.HarmonicCollapse

/-! ## Part A. Bridges between the definitions -/

section Bridges

/-! ### Collapse rule -/

theorem fibValue_eq : Statements.fibValue = Constant.HarmonicCollapse.value := rfl

theorem collapsed_eq : Statements.Collapsed = Constant.HarmonicCollapse.Collapsed := rfl

theorem step_iff {s t : Finset ℕ} : Statements.Step s t ↔ Constant.HarmonicCollapse.Step s t :=
  ⟨fun h => by cases h with | mk k h0 h1 h2 => exact .mk s k h0 h1 h2,
   fun h => by cases h with | mk k h0 h1 h2 => exact .mk s k h0 h1 h2⟩

theorem step_eq : Statements.Step = Constant.HarmonicCollapse.Step := by
  funext s t; exact propext step_iff

theorem stepN_iff {k : ℕ} {s t : Finset ℕ} :
    Statements.StepN k s t ↔ Constant.HarmonicCollapse.StepN k s t := by
  constructor
  · intro h
    induction h with
    | zero s => exact .zero s
    | succ hstep _ ih => exact .succ (step_iff.1 hstep) ih
  · intro h
    induction h with
    | zero s => exact .zero s
    | succ hstep _ ih => exact .succ (step_iff.2 hstep) ih

theorem stepN_eq : Statements.StepN = Constant.HarmonicCollapse.StepN := by
  funext k s t; exact propext stepN_iff

theorem phiValue_eq : Statements.phiValue = Constant.HarmonicCollapse.phiValue := rfl

theorem phiCollapsed_eq : Statements.PhiCollapsed = Constant.HarmonicCollapse.PhiCollapsed := rfl

theorem phiStep_iff {s t : Finset ℤ} :
    Statements.PhiStep s t ↔ Constant.HarmonicCollapse.PhiStep s t :=
  ⟨fun h => by cases h with | mk k h0 h1 h2 => exact .mk s k h0 h1 h2,
   fun h => by cases h with | mk k h0 h1 h2 => exact .mk s k h0 h1 h2⟩

theorem phiStep_eq : Statements.PhiStep = Constant.HarmonicCollapse.PhiStep := by
  funext s t; exact propext phiStep_iff

/-! ### The game -/

theorem state_eq : Statements.State = ZeckendorfGame.State := rfl

theorem start_eq : Statements.start = ZeckendorfGame.start := rfl

theorem combine_iff {s t : ℕ →₀ ℕ} : Statements.Combine s t ↔ ZeckendorfGame.Combine s t :=
  ⟨fun h => by
    cases h with
    | ones r => exact .ones r
    | consec r i hi => exact .consec r i hi,
   fun h => by
    cases h with
    | ones r => exact .ones r
    | consec r i hi => exact .consec r i hi⟩

theorem combine_eq : Statements.Combine = ZeckendorfGame.Combine := by
  funext s t; exact propext combine_iff

theorem split_iff {s t : ℕ →₀ ℕ} : Statements.Split s t ↔ ZeckendorfGame.Split s t :=
  ⟨fun h => by
    cases h with
    | twos r => exact .twos r
    | general r i hi => exact .general r i hi,
   fun h => by
    cases h with
    | twos r => exact .twos r
    | general r i hi => exact .general r i hi⟩

theorem split_eq : Statements.Split = ZeckendorfGame.Split := by
  funext s t; exact propext split_iff

theorem move_eq : Statements.Move = ZeckendorfGame.Move := by
  funext s t
  show (Statements.Combine s t ∨ Statements.Split s t) =
    (ZeckendorfGame.Combine s t ∨ ZeckendorfGame.Split s t)
  rw [combine_eq, split_eq]

theorem terminal_eq : Statements.Terminal = ZeckendorfGame.Terminal := by
  funext s
  show (∀ t, ¬ Statements.Move s t) = (∀ t, ¬ ZeckendorfGame.Move s t)
  rw [move_eq]

theorem wsum_eq : Statements.wsum = ZeckendorfGame.wsum := rfl

theorem value_eq : Statements.value = ZeckendorfGame.value := rfl

theorem count_eq : Statements.count = ZeckendorfGame.count := rfl

theorem potWeight_eq : Statements.potWeight = ZeckendorfGame.potWeight := rfl

theorem potential_eq : Statements.potential = ZeckendorfGame.potential := rfl

theorem zeckState_eq : Statements.zeckState = ZeckendorfGame.zeckState := rfl

theorem st_eq : Statements.st = ZeckendorfGame.st := rfl

theorem play_iff {L c : ℕ} {s t : ℕ →₀ ℕ} :
    Statements.Play L c s t ↔ ZeckendorfGame.Play L c s t := by
  constructor
  · intro h
    induction h with
    | nil s => exact .nil s
    | combine hstep _ ih => exact .combine (combine_iff.1 hstep) ih
    | split hstep _ ih => exact .split (split_iff.1 hstep) ih
  · intro h
    induction h with
    | nil s => exact .nil s
    | combine hstep _ ih => exact .combine (combine_iff.2 hstep) ih
    | split hstep _ ih => exact .split (split_iff.2 hstep) ih

theorem play_eq : Statements.Play = ZeckendorfGame.Play := by
  funext L c s t; exact propext play_iff

theorem statements_wins_iff {s : ℕ →₀ ℕ} :
    Statements.Wins s ↔ ∃ t, Statements.Move s t ∧ Statements.Loses t :=
  ⟨fun h => by cases h with | intro hm hl => exact ⟨_, hm, hl⟩, fun ⟨_, hm, hl⟩ => .intro hm hl⟩

theorem statements_loses_iff {s : ℕ →₀ ℕ} :
    Statements.Loses s ↔ ∀ t, Statements.Move s t → Statements.Wins t :=
  ⟨fun h => by cases h with | intro h => exact h, fun h => .intro h⟩

/-- `Wins` and `Loses` of `Statements.lean` agree with those of `ZeckendorfWinner.lean`.  Both
pairs satisfy the same recursive characterisation (`wins_iff`, `loses_iff`), and the converse of
the move relation is well founded. -/
theorem wins_loses_iff (s : ℕ →₀ ℕ) :
    (Statements.Wins s ↔ ZeckendorfGame.Wins s) ∧
      (Statements.Loses s ↔ ZeckendorfGame.Loses s) := by
  induction s using ZeckendorfGame.move_wellFounded.induction with
  | h s ih =>
    have hl : Statements.Loses s ↔ ZeckendorfGame.Loses s := by
      rw [statements_loses_iff, ZeckendorfGame.loses_iff, move_eq]
      exact forall_congr' fun t => forall_congr' fun ht => (ih t ht).1
    have hw : Statements.Wins s ↔ ZeckendorfGame.Wins s := by
      rw [statements_wins_iff, ZeckendorfGame.wins_iff, move_eq]
      exact exists_congr fun t => and_congr_right fun ht => (ih t ht).2
    exact ⟨hw, hl⟩

theorem wins_eq : Statements.Wins = ZeckendorfGame.Wins := by
  funext s; exact propext (wins_loses_iff s).1

theorem loses_eq : Statements.Loses = ZeckendorfGame.Loses := by
  funext s; exact propext (wins_loses_iff s).2

/-! ### Base `φ`, `ℤ[φ]` -/

theorem zPhiNonneg_eq : Statements.ZPhiNonneg = Constant.HarmonicCollapse.ZPhiNonneg := rfl

theorem digits_eq : Statements.digits = Constant.HarmonicCollapse.digits := rfl

/-- The existence of a digit set of value `x`, as in `Statements.EncodableIff`, is
`Encodable x` of `HarmonicEncoding.lean`. -/
theorem encodable_iff_exists (x : ℝ) :
    Constant.HarmonicCollapse.Encodable x ↔ ∃ s : Finset ℤ, Statements.phiValue s = x :=
  Iff.rfl

end Bridges

/-- Rewrites the definitions of `Statements.lean` into those of the proof files. -/
macro "bridge" : tactic =>
  `(tactic| simp only [fibValue_eq, collapsed_eq, step_eq, stepN_eq, phiValue_eq, phiCollapsed_eq,
      phiStep_eq, start_eq, combine_eq, split_eq, move_eq, terminal_eq, wsum_eq, value_eq,
      count_eq, potWeight_eq, potential_eq, zeckState_eq, st_eq, play_eq, wins_eq, loses_eq,
      digits_eq])

/-! ## Part B. The statements -/

/-! ### Part 1. Collapse rule, Fibonacci base -/

theorem stepValueEq : Statements.StepValueEq := by
  unfold Statements.StepValueEq; bridge
  exact fun _ _ h => h.value_eq
#print axioms stepValueEq

theorem existsCollapsed : Statements.ExistsCollapsed := by
  unfold Statements.ExistsCollapsed; bridge
  exact exists_collapsed
#print axioms existsCollapsed

theorem collapseEqZeckendorf : Statements.CollapseEqZeckendorf := by
  unfold Statements.CollapseEqZeckendorf; bridge
  exact fun _ _ h2 h ht => collapse_eq_zeckendorf h2 h ht
#print axioms collapseEqZeckendorf

theorem collapseUnique : Statements.CollapseUnique := by
  unfold Statements.CollapseUnique; bridge
  exact fun _ _ _ h2 h₁ c₁ h₂ c₂ => collapse_unique h2 h₁ c₁ h₂ c₂
#print axioms collapseUnique

theorem existsUniqueCollapse : Statements.ExistsUniqueCollapse := by
  unfold Statements.ExistsUniqueCollapse; bridge
  exact existsUnique_collapse
#print axioms existsUniqueCollapse

theorem collapseLength : Statements.CollapseLength := by
  unfold Statements.CollapseLength; bridge
  exact fun _ _ _ h2 h ht => collapse_length h2 h ht
#print axioms collapseLength

theorem existsCollapseOfLength : Statements.ExistsCollapseOfLength := by
  unfold Statements.ExistsCollapseOfLength; bridge
  exact exists_collapse_of_length
#print axioms existsCollapseOfLength

/-! ### Part 2. Collapse rule, base `φ` -/

theorem phiStepValueEq : Statements.PhiStepValueEq := by
  unfold Statements.PhiStepValueEq; bridge
  exact fun _ _ h => h.value_eq
#print axioms phiStepValueEq

theorem phiCollapsedEqOfValueEq : Statements.PhiCollapsedEqOfValueEq := by
  unfold Statements.PhiCollapsedEqOfValueEq; bridge
  exact fun _ _ hs ht h => hs.eq_of_phiValue_eq ht h
#print axioms phiCollapsedEqOfValueEq

theorem existsUniquePhiCollapse : Statements.ExistsUniquePhiCollapse := by
  unfold Statements.ExistsUniquePhiCollapse; bridge
  exact existsUnique_phiCollapse
#print axioms existsUniquePhiCollapse

/-! ### Part 3. The game -/

theorem moveValueEq : Statements.MoveValueEq := by
  unfold Statements.MoveValueEq; bridge
  exact fun _ _ h => h.value_eq
#print axioms moveValueEq

theorem movePotentialLt : Statements.MovePotentialLt := by
  unfold Statements.MovePotentialLt; bridge
  exact fun _ _ h => h.potential_lt
#print axioms movePotentialLt

theorem moveWellFounded : Statements.MoveWellFounded := by
  unfold Statements.MoveWellFounded; bridge
  exact ZeckendorfGame.move_wellFounded
#print axioms moveWellFounded

theorem noInfinitePlay : Statements.NoInfinitePlay := by
  unfold Statements.NoInfinitePlay; bridge
  exact ZeckendorfGame.no_infinite_play
#print axioms noInfinitePlay

theorem existsTerminal : Statements.ExistsTerminal := by
  unfold Statements.ExistsTerminal; bridge
  exact ZeckendorfGame.exists_terminal
#print axioms existsTerminal

theorem terminalEqZeckState : Statements.TerminalEqZeckState := by
  unfold Statements.TerminalEqZeckState; bridge
  exact fun _ h h0 => h.eq_zeckState h0
#print axioms terminalEqZeckState

theorem terminalIffEqZeckState : Statements.TerminalIffEqZeckState := by
  unfold Statements.TerminalIffEqZeckState; bridge
  exact fun _ _ h => ZeckendorfGame.terminal_iff_eq_zeckState h
#print axioms terminalIffEqZeckState

theorem valueZeckState : Statements.ValueZeckState := by
  unfold Statements.ValueZeckState; bridge
  exact ZeckendorfGame.value_zeckState
#print axioms valueZeckState

theorem countZeckState : Statements.CountZeckState := by
  unfold Statements.CountZeckState; bridge
  exact ZeckendorfGame.count_zeckState
#print axioms countZeckState

theorem playCombineCount : Statements.PlayCombineCount := by
  unfold Statements.PlayCombineCount; bridge
  exact fun _ _ _ _ h ht => ZeckendorfGame.play_combine_count h ht
#print axioms playCombineCount

theorem playLengthGe : Statements.PlayLengthGe := by
  unfold Statements.PlayLengthGe; bridge
  exact fun _ _ _ _ h ht => ZeckendorfGame.play_length_ge h ht
#print axioms playLengthGe

theorem existsShortestPlay : Statements.ExistsShortestPlay := by
  unfold Statements.ExistsShortestPlay; bridge
  exact ZeckendorfGame.exists_shortest_play
#print axioms existsShortestPlay

theorem winsOrLoses : Statements.WinsOrLoses := by
  unfold Statements.WinsOrLoses; bridge
  exact ZeckendorfGame.wins_or_loses
#print axioms winsOrLoses

theorem notWinsOfLoses : Statements.NotWinsOfLoses := by
  unfold Statements.NotWinsOfLoses; bridge
  exact fun _ h => ZeckendorfGame.not_wins_of_loses h
#print axioms notWinsOfLoses

theorem moveStIff : Statements.MoveStIff := by
  unfold Statements.MoveStIff; bridge
  exact fun _ _ _ _ _ _ hok => ZeckendorfGame.move_st_iff hok
#print axioms moveStIff

theorem losesStOfNineLe : Statements.LosesStOfNineLe := by
  unfold Statements.LosesStOfNineLe; bridge
  exact ZeckendorfGame.loses_st_of_nine_le
#print axioms losesStOfNineLe

theorem losesStSmall : Statements.LosesStSmall := by
  unfold Statements.LosesStSmall; bridge
  exact ZeckendorfGame.loses_st_small
#print axioms losesStSmall

theorem playerTwoWins : Statements.PlayerTwoWins := by
  unfold Statements.PlayerTwoWins; bridge
  exact ZeckendorfGame.player_two_wins
#print axioms playerTwoWins

theorem playerOneWinsTwo : Statements.PlayerOneWinsTwo := by
  unfold Statements.PlayerOneWinsTwo; bridge
  exact ZeckendorfGame.player_one_wins_two
#print axioms playerOneWinsTwo

/-! ### Part 4. Base-`φ` encodings of the non-negative elements of `ℤ[φ]` -/

theorem existsCollapsedEncodingInt : Statements.ExistsCollapsedEncodingInt := by
  unfold Statements.ExistsCollapsedEncodingInt; bridge
  exact exists_collapsed_encoding_int
#print axioms existsCollapsedEncodingInt

theorem existsUniqueEncodingInt : Statements.ExistsUniqueEncodingInt := by
  unfold Statements.ExistsUniqueEncodingInt; bridge
  exact existsUnique_encoding_int
#print axioms existsUniqueEncodingInt

theorem phiValueEqInt : Statements.PhiValueEqInt := by
  unfold Statements.PhiValueEqInt; bridge
  exact phiValue_eq_int
#print axioms phiValueEqInt

theorem intCoeffUnique : Statements.IntCoeffUnique :=
  fun _ _ _ _ h => int_coeff_unique h
#print axioms intCoeffUnique

theorem encodableIff : Statements.EncodableIff := by
  unfold Statements.EncodableIff; bridge
  exact encodable_iff
#print axioms encodableIff

/-- The types `{s // Statements.PhiCollapsed s}` and `Statements.ZPhiNonneg` are those of
`BergmanZPhi.lean` by `phiCollapsed_eq` and `zPhiNonneg_eq`, which hold by `rfl`. -/
theorem collapsedEquivZPhiNonneg : Statements.CollapsedEquivZPhiNonneg :=
  ⟨Constant.HarmonicCollapse.collapsedEquivZPhiNonneg, collapsedEquivZPhiNonneg_eq_iff⟩
#print axioms collapsedEquivZPhiNonneg

theorem digitsAddSum : Statements.DigitsAddSum := by
  unfold Statements.DigitsAddSum; bridge
  exact digits_add_sum
#print axioms digitsAddSum

/-- If `phiValue s = a + b φ` then the pair attached to `s` in `BergmanZPhi.lean` is `(a, b)`. -/
theorem pair_eq {s : Finset ℤ} (hs : PhiCollapsed s) {a b : ℤ}
    (h : phiValue s = (a : ℝ) + b * Real.goldenRatio) :
    (Constant.HarmonicCollapse.collapsedEquivZPhiNonneg ⟨s, hs⟩).1 = (a, b) :=
  congrArg Subtype.val
    ((collapsedEquivZPhiNonneg_eq_iff ⟨s, hs⟩ ⟨(a, b), h ▸ phiValue_nonneg s⟩).2 h)

theorem addIff : Statements.AddIff := by
  unfold Statements.AddIff; bridge
  intro s t u hs ht hu a b c d e f ha hc he
  have key := collapsedEquivZPhiNonneg_add_iff ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩
  rw [pair_eq hs ha, pair_eq ht hc, pair_eq hu he, Prod.mk_add_mk, Prod.mk.injEq] at key
  exact key
#print axioms addIff

theorem existsUniqueAdd : Statements.ExistsUniqueAdd := by
  unfold Statements.ExistsUniqueAdd; bridge
  intro s t hs ht a b c d ha hc
  obtain ⟨u, hu, huniq⟩ := existsUnique_collapsedEquivZPhiNonneg_add ⟨s, hs⟩ ⟨t, ht⟩
  rw [pair_eq hs ha, pair_eq ht hc, Prod.mk_add_mk] at hu
  refine ⟨u.1, ⟨u.2, ?_⟩, ?_⟩
  · have h := collapsedEquivZPhiNonneg_apply u
    rw [hu] at h
    exact h
  · rintro w ⟨hw, hv⟩
    have h := huniq ⟨w, hw⟩ (by
      show (Constant.HarmonicCollapse.collapsedEquivZPhiNonneg ⟨w, hw⟩).1 =
        (Constant.HarmonicCollapse.collapsedEquivZPhiNonneg ⟨s, hs⟩).1 +
          (Constant.HarmonicCollapse.collapsedEquivZPhiNonneg ⟨t, ht⟩).1
      rw [pair_eq hs ha, pair_eq ht hc, Prod.mk_add_mk]
      exact pair_eq hw hv)
    exact congrArg Subtype.val h
#print axioms existsUniqueAdd

theorem addIffOfDisjoint : Statements.AddIffOfDisjoint := by
  unfold Statements.AddIffOfDisjoint; bridge
  intro s t u hs ht hu hd a b c d e f ha hc he
  have key := collapsedEquivZPhiNonneg_add_iff_of_disjoint ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩ hd
  rw [pair_eq hs ha, pair_eq ht hc, pair_eq hu he, Prod.mk_add_mk, Prod.mk.injEq] at key
  exact key
#print axioms addIffOfDisjoint

end Verify
