import ZeckendorfWinner

/-! Axioms used by the theorems cited in `README.md` and in the paper. -/

open ZeckendorfGame

-- Collapse rule, Fibonacci base
#print axioms Constant.HarmonicCollapse.Step.value_eq
#print axioms Constant.HarmonicCollapse.exists_collapsed
#print axioms Constant.HarmonicCollapse.collapse_eq_zeckendorf
#print axioms Constant.HarmonicCollapse.collapse_unique
#print axioms Constant.HarmonicCollapse.existsUnique_collapse
#print axioms Constant.HarmonicCollapse.collapse_length
#print axioms Constant.HarmonicCollapse.exists_collapse_of_length
-- Collapse rule, base φ
#print axioms Constant.HarmonicCollapse.PhiStep.value_eq
#print axioms Constant.HarmonicCollapse.PhiCollapsed.eq_of_phiValue_eq
#print axioms Constant.HarmonicCollapse.existsUnique_phiCollapse
-- The game: invariance, termination, terminal state
#print axioms Move.value_eq
#print axioms Move.potential_lt
#print axioms move_wellFounded
#print axioms no_infinite_play
#print axioms exists_terminal
#print axioms terminal_iff_eq_zeckState
#print axioms value_zeckState
#print axioms count_zeckState
-- Game lengths
#print axioms play_combine_count
#print axioms play_length_ge
#print axioms exists_shortest_play
-- The winner
#print axioms wins_or_loses
#print axioms not_wins_of_loses
#print axioms move_st_iff
#print axioms evalTree_sound
#print axioms loses_st_of_nine_le
#print axioms loses_st_small
#print axioms player_two_wins
#print axioms player_one_wins_two
