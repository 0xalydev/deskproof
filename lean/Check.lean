import DeskProof
open DeskProof
-- 1. the total floor never moves
#print axioms total_floor_never_moves
#print axioms total_floor_ops
#print axioms new_day_resets
-- 2-3. payouts
#print axioms payout_within_profit
#print axioms payout_split_exact
#print axioms direct_payout_band
#print axioms onestep_payout_all
#print axioms payout_keeps_daily_room
-- 4. evaluation profit is never paid
#print axioms eval_request_refused
#print axioms eval_never_paid
-- 5. a breach always ends the desk
#print axioms breach_ends_desk
#print axioms active_above_floors
#print axioms ended_is_final
-- 6. a passed evaluation creates exactly one funded desk
#print axioms pass_opens_funded
#print axioms passed_eval_one_funded
#print axioms target_after_closing_fee
-- 7. reserve ledger
#print axioms reserve_ledger_step
#print axioms reserve_ledger
-- holder desks
#print axioms holder_sold_closes
#print axioms holder_price_fall_pauses
#print axioms holder_short_blocks_opening
#print axioms holder_can_close
