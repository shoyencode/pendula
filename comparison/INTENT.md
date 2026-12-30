# What each program is meant to show

Written before the first run. `kind`: correct, mistake (realistic bug), spec (the contract is the problem), hard (correct but hard to prove), unsupported.

| Program | Kind | Meant to show |
|---|---|---|
| `p01_shipping_fee` | correct | Tiered fee by weight plus an express surcharge; full case-by-case contract. Expected PROVED. |
| `p02_loyalty_discount` | correct | Fixed discount per loyalty tier, never above the price; record input. Expected PROVED. |
| `p03_coupon_floor` | mistake | Two coupons subtracted from a price; the code forgets the floor at zero. Expected REFUTED with a witness where the coupons exceed the price. |
| `p04_ticket_category` | correct | Ticket price by age band, with a refusal for impossible ages. Expected PROVED. |
| `p05_loan_boundary` | mistake | Loan eligibility with ordered refusals; the code uses <= where the rule says <. Expected REFUTED at income exactly 2000. |
| `p06_opening_hours` | correct | Is a shop open at a minute of the day, including a window that crosses midnight. Expected PROVED. |
| `p07_meeting_overlap` | mistake | Do two half-open time slots overlap; the code counts touching slots as overlapping. Expected REFUTED where one ends when the other starts. |
| `p08_shift_duration` | correct | Length of a shift that may cross midnight; arithmetic stated on mathematical integers. Expected PROVED. |
| `p09_rate_limiter` | correct | State transition of a request counter with a window reset; record in and out. Expected PROVED. |
| `p10_withdrawal_overflow` | mistake | Daily withdrawal limit where spent + amount can overflow I32 because nothing bounds the amount. Expected REFUTED for overflow. |
| `p11_bounds_only` | spec | A setpoint clamp whose contract only says the result stays within bounds: correct code, but the contract allows many results. Shows how a partial property is treated (expected REFUTED, not unique). |
| `p12_fee_monotonic` | hard | Relational property through calls: a heavier parcel never costs less. Correct; needs reasoning over two calls. Expected PROVED if the search copes. |
| `p13_seat_table` | correct | Booking a seat in a two-entry table: the table type, its errors and a lookup. Contract states each refusal and the stored entry. Expected PROVED. |
| `p14_stock_transfer` | correct | Moving stock between two warehouses: nothing is created or lost. Expected PROVED. |
| `p15_order_states` | mistake | Order state machine (0 new, 1 paid, 2 shipped, 3 cancelled); the code lets a shipped order be cancelled. Expected REFUTED with state 2, event cancel. |
| `p16_approval_flow` | correct | Two-person approval of a document: the author cannot approve, two distinct approvers publish. Expected PROVED. |
| `p17_never_odd` | hard | Two equal instalments never total 101. True over integers, but false over rationals, which is what elimination reasons about. Expected not PROVED although correct. |
| `p18_account_checks` | hard | Ten independent yes/no checks that must all pass; correct, but the contract splits into many branches. Expected a branch or elimination limit, or PROVED. |
| `p19_cart_extras` | hard | Cart total with eight optional extras: correct, 256 paths. Expected a symbolic or branch limit. |
| `p20_missing_guard` | mistake | A caller uses a helper from another module without ensuring the helper's precondition. Expected REFUTED with a negative quantity. |
| `p21_clashing_rules` | spec | Two business rules overlap and demand different prices (free above 100, never below 5). Expected REFUTED: no result satisfies both. |
| `p22_impossible_precondition` | spec | Preconditions that no input satisfies (a copy-paste slip), so every promise holds vacuously. Expected not PROVED, with an empty-domain message. |
| `p23_invoice_lines` | unsupported | Summing invoice lines with Vec and iterate, the natural way to write it. Expected refusal. |
| `p24_late_fee` | unsupported | A late fee that grows day by day, written with iterate on plain integers. Expected refusal. |

## Added after the first run

The first run stopped on `SYMBOLIC_LIMIT` for many of the programs above. These second drafts keep the
code and write the contract more compactly, so that the two checkers have something to decide.

| Program | Kind | Meant to show |
|---|---|---|
| `p01b_shipping_fee` | second draft | Same program as p01_shipping_fee, contract written as one if-chain. |
| `p04b_ticket_category` | second draft | Same program as p04_ticket_category, contract written as one if-chain. |
| `p05b_loan_boundary` | second draft | Same program as p05_loan_boundary, contract written as one if-chain. |
| `p09b_rate_limiter` | second draft | Same program as p09_rate_limiter, contract written as one if-chain. |
| `p15b_order_states` | second draft | Same program as p15_order_states, contract written as one if-chain. |
| `p16b_approval_flow` | second draft | Same program as p16_approval_flow, contract written as one if-chain. |
| `p13b_seat_table` | second draft | Same program as p13_seat_table, contract written as one if-chain. |
| `p12b_fee_monotonic` | second draft | Same property with a two-band table. |

## Pairs for `diff`

| Pair | Baseline | Meant to show |
|---|---|---|
| `d1_same_behaviour` | `p01_shipping_fee` | Refactor with the same behaviour: surcharge pushed into each branch. Expected PROVED. |
| `d2_broken_boundary` | `p04_ticket_category` | The edit moves the senior boundary in the code only. Expected REFUTED. |
| `d3_weakened_contract` | `p09_rate_limiter` | The edit drops one promise and breaks it. Expected REFUTED. |
| `d4_changed_price` | `p04_ticket_category` | Price change in code and contract together. A change of behaviour: expected not PROVED. |
| `e1_same_behaviour` | `p01b_shipping_fee` | d1 on the second draft. Expected PROVED. (added after the first run) |
| `e2_broken_boundary` | `p04b_ticket_category` | d2 on the second draft. Expected REFUTED. (added after the first run) |
| `e3_weakened_contract` | `p10_withdrawal_overflow` | The overflow is fixed by bounding the amount: a repair. Expected PROVED or a reported change. (added after the first run) |
| `e4_changed_price` | `p14_stock_transfer` | A new refusal case in code and contract. Expected not PROVED. (added after the first run) |
