import os
P = {}
def p(name, kind, intent, **files):
    P[name] = (kind, intent, files)

p("p01_shipping_fee","correct","Tiered fee by weight plus an express surcharge; full case-by-case contract. Expected PROVED.",
Shipping='''module Shipping;
const Light: I32 = 1000;
const Heavy: I32 = 5000;
fn fee(grams: I32, express: Bool) -> Result<I32, BadWeight>
  ensures rejected: grams <= 0 implies result = error(BadWeight);
  ensures light: (grams > 0 and grams <= Light) implies result = ok(if express then 900 else 400);
  ensures medium: (grams > Light and grams <= Heavy) implies result = ok(if express then 1300 else 800);
  ensures heavy: grams > Heavy implies result = ok(if express then 2000 else 1500);
{
  if grams <= 0 then error(BadWeight)
  else
    bind base = if grams <= Light then 400 else if grams <= Heavy then 800 else 1500;
    ok(if express then base + 500 else base)
}
''')

p("p02_loyalty_discount","correct","Fixed discount per loyalty tier, never above the price; record input. Expected PROVED.",
Loyalty='''module Loyalty;
record Order { total: I32, years: I32 }
fn discounted(order: Order) -> I32
  requires priced: order.total >= 0 and order.total <= 1000000;
  requires seniority: order.years >= 0;
  ensures price:
    bind off = if order.years >= 5 then 1000 else if order.years >= 2 then 500 else 0;
    if order.total >= off then as_int(result) = as_int(order.total) - as_int(off)
    else result = 0;
{
  bind off = if order.years >= 5 then 1000 else if order.years >= 2 then 500 else 0;
  if order.total >= off then order.total - off else 0
}
''')

p("p03_coupon_floor","mistake","Two coupons subtracted from a price; the code forgets the floor at zero. Expected REFUTED with a witness where the coupons exceed the price.",
Coupons='''module Coupons;
fn payable(price: I32, first: I32, second: I32) -> I32
  requires priced: price >= 0 and price <= 100000;
  requires coupons: first >= 0 and first <= 100000 and second >= 0 and second <= 100000;
  ensures amount:
    if as_int(price) >= as_int(first) + as_int(second)
    then as_int(result) = as_int(price) - as_int(first) - as_int(second)
    else result = 0;
{
  price - first - second
}
''')

p("p04_ticket_category","correct","Ticket price by age band, with a refusal for impossible ages. Expected PROVED.",
Tickets='''module Tickets;
fn price(age: I32, member: Bool) -> Result<I32, BadAge>
  ensures impossible: (age < 0 or age > 130) implies result = error(BadAge);
  ensures child: (age >= 0 and age < 12) implies result = ok(500);
  ensures adult: (age >= 12 and age < 65) implies result = ok(if member then 900 else 1200);
  ensures senior: (age >= 65 and age <= 130) implies result = ok(700);
{
  if age < 0 or age > 130 then error(BadAge)
  else if age < 12 then ok(500)
  else if age < 65 then ok(if member then 900 else 1200)
  else ok(700)
}
''')

p("p05_loan_boundary","mistake","Loan eligibility with ordered refusals; the code uses <= where the rule says <. Expected REFUTED at income exactly 2000.",
Loan='''module Loan;
fn decide(age: I32, income: I32, debts: I32) -> Result<I32, TooYoung, LowIncome, Indebted>
  requires amounts: income >= 0 and debts >= 0;
  ensures young: age < 18 implies result = error(TooYoung);
  ensures poor: (age >= 18 and income < 2000) implies result = error(LowIncome);
  ensures owing: (age >= 18 and income >= 2000 and debts > 5000) implies result = error(Indebted);
  ensures granted: (age >= 18 and income >= 2000 and debts <= 5000) implies result = ok(income);
{
  if age < 18 then error(TooYoung)
  else if income <= 2000 then error(LowIncome)
  else if debts > 5000 then error(Indebted)
  else ok(income)
}
''')

p("p06_opening_hours","correct","Is a shop open at a minute of the day, including a window that crosses midnight. Expected PROVED.",
Hours='''module Hours;
const Day: I32 = 1440;
fn open(minute: I32, from: I32, to: I32) -> Bool
  requires clock: minute >= 0 and minute < Day and from >= 0 and from < Day and to >= 0 and to < Day;
  ensures window: result = (if from <= to then minute >= from and minute < to else minute >= from or minute < to);
{
  if from <= to then minute >= from and minute < to
  else minute >= from or minute < to
}
''')

p("p07_meeting_overlap","mistake","Do two half-open time slots overlap; the code counts touching slots as overlapping. Expected REFUTED where one ends when the other starts.",
Slots='''module Slots;
record Slot { start: I32, end: I32 }
fn overlaps(a: Slot, b: Slot) -> Bool
  requires ordered: a.start < a.end and b.start < b.end;
  ensures halfOpen: result = (a.start < b.end and b.start < a.end);
{
  a.start <= b.end and b.start <= a.end
}
''')

p("p08_shift_duration","correct","Length of a shift that may cross midnight; arithmetic stated on mathematical integers. Expected PROVED.",
Shift='''module Shift;
const Day: I32 = 1440;
fn duration(start: I32, finish: I32) -> I32
  requires clock: start >= 0 and start < Day and finish >= 0 and finish < Day;
  ensures length:
    if finish >= start then as_int(result) = as_int(finish) - as_int(start)
    else as_int(result) = as_int(finish) - as_int(start) + as_int(Day);
{
  if finish >= start then finish - start else finish - start + Day
}
''')

p("p09_rate_limiter","correct","State transition of a request counter with a window reset; record in and out. Expected PROVED.",
Limiter='''module Limiter;
record State { window: I32, used: I32 }
const Quota: I32 = 100;
fn request(state: State, window: I32) -> Result<State, Exhausted, Stale>
  requires sane: state.used >= 0 and state.used <= Quota;
  ensures past: window < state.window implies result = error(Stale);
  ensures fresh: window > state.window implies result = ok(State { window: window, used: 1 });
  ensures same: (window = state.window and state.used < Quota) implies
    (case result {
      ok(bind next) => next.window = window and as_int(next.used) = as_int(state.used) + as_int(1);
      error(Exhausted) => false;
      error(Stale) => false;
    });
  ensures full: (window = state.window and state.used = Quota) implies result = error(Exhausted);
{
  if window < state.window then error(Stale)
  else if window > state.window then ok(State { window: window, used: 1 })
  else if state.used < Quota then ok(State { window: state.window, used: state.used + 1 })
  else error(Exhausted)
}
''')

p("p10_withdrawal_overflow","mistake","Daily withdrawal limit where spent + amount can overflow I32 because nothing bounds the amount. Expected REFUTED for overflow.",
Bank='''module Bank;
const Limit: I32 = 50000;
fn withdraw(spent: I32, amount: I32) -> Result<I32, Refused>
  requires history: spent >= 0 and spent <= Limit;
  requires positive: amount > 0;
  ensures allowed: as_int(spent) + as_int(amount) <= as_int(Limit) implies
    (case result { ok(bind total) => as_int(total) = as_int(spent) + as_int(amount); error(Refused) => false; });
  ensures denied: as_int(spent) + as_int(amount) > as_int(Limit) implies result = error(Refused);
{
  bind total = spent + amount;
  if total <= Limit then ok(total) else error(Refused)
}
''')

p("p11_bounds_only","spec","A setpoint clamp whose contract only says the result stays within bounds: correct code, but the contract allows many results. Shows how a partial property is treated (expected REFUTED, not unique).",
Clamp='''module Clamp;
fn setpoint(wanted: I32) -> I32
  ensures within: result >= 16 and result <= 24;
{
  if wanted < 16 then 16 else if wanted > 24 then 24 else wanted
}
''')

p("p12_fee_monotonic","hard","Relational property through calls: a heavier parcel never costs less. Correct; needs reasoning over two calls. Expected PROVED if the search copes.",
Monotonic='''module Monotonic;
fn fee(grams: I32) -> I32
  ensures table: result = (if grams <= 500 then 300 else if grams <= 1000 then 450
    else if grams <= 2000 then 700 else if grams <= 5000 then 1100 else 1900);
{
  if grams <= 500 then 300 else if grams <= 1000 then 450
  else if grams <= 2000 then 700 else if grams <= 5000 then 1100 else 1900
}
fn heavierNeverCheaper(a: I32, b: I32) -> Bool
  requires order: a <= b;
  ensures holds: result = true;
{
  fee(a) <= fee(b)
}
''')

p("p13_seat_table","correct","Booking a seat in a two-entry table: the table type, its errors and a lookup. Contract states each refusal and the stored entry. Expected PROVED.",
Seats='''module Seats;
record Booking { quantite: I32, titulaire: I32 }
table Plan[2] of Booking;
fn book(plan: Plan, seat: I32, count: I32, holder: I32) -> Result<Plan, Invalid, Doublon, Pleine>
  ensures bad: count <= 0 implies result = error(Invalid);
  ensures inserted: count > 0 implies
    (case table_insert[plan, seat, count, holder] {
      ok(bind expected) => result = ok(expected);
      error(Doublon) => result = error(Doublon);
      error(Pleine) => result = error(Pleine);
    });
{
  if count <= 0 then error(Invalid)
  else case table_insert[plan, seat, count, holder] {
    ok(bind updated) => ok(updated);
    error(Doublon) => error(Doublon);
    error(Pleine) => error(Pleine);
  }
}
''')

p("p14_stock_transfer","correct","Moving stock between two warehouses: nothing is created or lost. Expected PROVED.",
Transfer='''module Transfer;
record Pair { source: I32, target: I32 }
fn move(stock: Pair, amount: I32) -> Result<Pair, Refused>
  requires levels: stock.source >= 0 and stock.source <= 100000 and stock.target >= 0 and stock.target <= 100000;
  ensures refused: (amount <= 0 or amount > stock.source) implies result = error(Refused);
  ensures moved: (amount > 0 and amount <= stock.source) implies
    (case result {
      ok(bind after) =>
        as_int(after.source) = as_int(stock.source) - as_int(amount) and
        as_int(after.target) = as_int(stock.target) + as_int(amount);
      error(Refused) => false;
    });
{
  if amount <= 0 or amount > stock.source then error(Refused)
  else ok(Pair { source: stock.source - amount, target: stock.target + amount })
}
''')

p("p15_order_states","mistake","Order state machine (0 new, 1 paid, 2 shipped, 3 cancelled); the code lets a shipped order be cancelled. Expected REFUTED with state 2, event cancel.",
Orders='''module Orders;
const New: I32 = 0;
const Paid: I32 = 1;
const Shipped: I32 = 2;
const Cancelled: I32 = 3;
fn step(state: I32, event: I32) -> Result<I32, Forbidden>
  requires known: state >= New and state <= Cancelled and event >= Paid and event <= Cancelled;
  ensures pay: event = Paid implies result = (if state = New then ok(Paid) else error(Forbidden));
  ensures ship: event = Shipped implies result = (if state = Paid then ok(Shipped) else error(Forbidden));
  ensures cancel: event = Cancelled implies result = (if state = New or state = Paid then ok(Cancelled) else error(Forbidden));
{
  if event = Paid then (if state = New then ok(Paid) else error(Forbidden))
  else if event = Shipped then (if state = Paid then ok(Shipped) else error(Forbidden))
  else if state = Cancelled then error(Forbidden) else ok(Cancelled)
}
''')

p("p16_approval_flow","correct","Two-person approval of a document: the author cannot approve, two distinct approvers publish. Expected PROVED.",
Review='''module Review;
record Doc { author: I32, first: I32, published: Bool }
fn approve(doc: Doc, who: I32) -> Result<Doc, OwnWork, Twice, Closed>
  requires ids: doc.author > 0 and doc.first >= 0 and who > 0;
  ensures closed: doc.published implies result = error(Closed);
  ensures own: (not doc.published and who = doc.author) implies result = error(OwnWork);
  ensures twice: (not doc.published and who != doc.author and who = doc.first) implies result = error(Twice);
  ensures firstOne: (not doc.published and who != doc.author and doc.first = 0) implies
    result = ok(Doc { author: doc.author, first: who, published: false });
  ensures second: (not doc.published and who != doc.author and doc.first != 0 and who != doc.first) implies
    result = ok(Doc { author: doc.author, first: doc.first, published: true });
{
  if doc.published then error(Closed)
  else if who = doc.author then error(OwnWork)
  else if who = doc.first then error(Twice)
  else if doc.first = 0 then ok(Doc { author: doc.author, first: who, published: false })
  else ok(Doc { author: doc.author, first: doc.first, published: true })
}
''')

p("p17_never_odd","hard","Two equal instalments never total 101. True over integers, but false over rationals, which is what elimination reasons about. Expected not PROVED although correct.",
Instalments='''module Instalments;
fn total(half: I32) -> I32
  requires range: half >= 0 and half <= 1000;
  ensures doubled: as_int(result) = as_int(half) + as_int(half);
  ensures neverOdd: result != 101;
{
  half + half
}
''')

p("p18_account_checks","hard","Ten independent yes/no checks that must all pass; correct, but the contract splits into many branches. Expected a branch or elimination limit, or PROVED.",
Checks='''module Checks;
fn accept(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool, i: Bool, j: Bool) -> Bool
  ensures all: result = (a and b and c and d and e and f and g and h and i and j);
{
  if not a then false else if not b then false else if not c then false
  else if not d then false else if not e then false else if not f then false
  else if not g then false else if not h then false else if not i then false else j
}
''')

p("p19_cart_extras","hard","Cart total with eight optional extras: correct, 256 paths. Expected a symbolic or branch limit.",
Cart='''module Cart;
fn total(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool) -> I32
  ensures exact: as_int(result) =
    as_int(if a then 1 else 0) + as_int(if b then 2 else 0) + as_int(if c then 4 else 0) +
    as_int(if d then 8 else 0) + as_int(if e then 16 else 0) + as_int(if f then 32 else 0) +
    as_int(if g then 64 else 0) + as_int(if h then 128 else 0);
{
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0) +
  (if e then 16 else 0) + (if f then 32 else 0) + (if g then 64 else 0) + (if h then 128 else 0)
}
''')

p("p20_missing_guard","mistake","A caller uses a helper from another module without ensuring the helper's precondition. Expected REFUTED with a negative quantity.",
Catalog='''module Catalog;
fn lineFee(quantity: I32) -> I32
  requires positive: quantity > 0;
  ensures fee: result = (if quantity > 10 then 0 else 250);
{
  if quantity > 10 then 0 else 250
}
''',
Basket='''module Basket;
import Catalog;
fn fee(quantity: I32) -> I32
  requires bounded: quantity >= -100 and quantity <= 100;
  ensures fee: result = (if quantity > 10 then 0 else 250);
{
  Catalog::lineFee(quantity)
}
''')

p("p21_clashing_rules","spec","Two business rules overlap and demand different prices (free above 100, never below 5). Expected REFUTED: no result satisfies both.",
Pricing='''module Pricing;
fn charge(amount: I32) -> I32
  requires bounded: amount >= 0 and amount <= 1000;
  ensures freeOver: amount > 100 implies result = 0;
  ensures minimum: result >= 5;
  ensures otherwise: amount <= 100 implies result = 5;
{
  if amount > 100 then 0 else 5
}
''')

p("p22_impossible_precondition","spec","Preconditions that no input satisfies (a copy-paste slip), so every promise holds vacuously. Expected not PROVED, with an empty-domain message.",
Minor='''module Minor;
fn rebate(age: I32) -> I32
  requires adult: age >= 18;
  requires student: age < 18;
  ensures free: result = 0;
{
  0
}
''')

p("p23_invoice_lines","unsupported","Summing invoice lines with Vec and iterate, the natural way to write it. Expected refusal.",
Invoice='''module Invoice;
fn total(lines: Vec[I32]) -> I32
  ensures any: result >= 0 or result < 0;
{
  iterate[vec_length[lines], 0, i, sum, sum + vec_get[lines, i]]
}
''')

p("p24_late_fee","unsupported","A late fee that grows day by day, written with iterate on plain integers. Expected refusal.",
LateFee='''module LateFee;
fn fee(days: I32) -> I32
  requires bounded: days >= 0 and days <= 30;
  ensures capped: result >= 0 or result < 0;
{
  iterate[days, 0, i, sum, if sum < 1000 then sum + 50 else sum]
}
''')


# Second drafts: written after the first run stopped on SYMBOLIC_LIMIT. One clause each, same code.
p("p01b_shipping_fee","second draft","Same program as p01_shipping_fee, contract written as one if-chain.",
Shipping='''module Shipping;
const Light: I32 = 1000;
const Heavy: I32 = 5000;
fn fee(grams: I32, express: Bool) -> Result<I32, BadWeight>
  ensures fee: result = (if grams <= 0 then error(BadWeight)
    else if grams <= Light then ok(if express then 900 else 400)
    else if grams <= Heavy then ok(if express then 1300 else 800)
    else ok(if express then 2000 else 1500));
{
  if grams <= 0 then error(BadWeight)
  else
    bind base = if grams <= Light then 400 else if grams <= Heavy then 800 else 1500;
    ok(if express then base + 500 else base)
}
''')
p("p04b_ticket_category","second draft","Same program as p04_ticket_category, contract written as one if-chain.",
Tickets='''module Tickets;
fn price(age: I32, member: Bool) -> Result<I32, BadAge>
  ensures fare: result = (if age < 0 or age > 130 then error(BadAge)
    else if age < 12 then ok(500) else if age < 65 then ok(if member then 900 else 1200) else ok(700));
{
  if age < 0 or age > 130 then error(BadAge)
  else if age < 12 then ok(500)
  else if age < 65 then ok(if member then 900 else 1200)
  else ok(700)
}
''')
p("p05b_loan_boundary","second draft","Same program as p05_loan_boundary, contract written as one if-chain.",
Loan='''module Loan;
fn decide(age: I32, income: I32, debts: I32) -> Result<I32, TooYoung, LowIncome, Indebted>
  requires amounts: income >= 0 and debts >= 0;
  ensures verdict: result = (if age < 18 then error(TooYoung) else if income < 2000 then error(LowIncome)
    else if debts > 5000 then error(Indebted) else ok(income));
{
  if age < 18 then error(TooYoung)
  else if income <= 2000 then error(LowIncome)
  else if debts > 5000 then error(Indebted)
  else ok(income)
}
''')
p("p09b_rate_limiter","second draft","Same program as p09_rate_limiter, contract written as one if-chain.",
Limiter='''module Limiter;
record State { window: I32, used: I32 }
const Quota: I32 = 100;
fn request(state: State, window: I32) -> Result<State, Exhausted, Stale>
  requires sane: state.used >= 0 and state.used <= Quota;
  ensures next: result = (if window < state.window then error(Stale)
    else if window > state.window then ok(State { window: window, used: 1 })
    else if state.used < Quota then ok(State { window: window, used: state.used + 1 })
    else error(Exhausted));
{
  if window < state.window then error(Stale)
  else if window > state.window then ok(State { window: window, used: 1 })
  else if state.used < Quota then ok(State { window: state.window, used: state.used + 1 })
  else error(Exhausted)
}
''')
p("p15b_order_states","second draft","Same program as p15_order_states, contract written as one if-chain.",
Orders='''module Orders;
const New: I32 = 0;
const Paid: I32 = 1;
const Shipped: I32 = 2;
const Cancelled: I32 = 3;
fn step(state: I32, event: I32) -> Result<I32, Forbidden>
  requires known: state >= New and state <= Cancelled and event >= Paid and event <= Cancelled;
  ensures next: result = (if event = Paid and state = New then ok(Paid)
    else if event = Shipped and state = Paid then ok(Shipped)
    else if event = Cancelled and (state = New or state = Paid) then ok(Cancelled)
    else error(Forbidden));
{
  if event = Paid then (if state = New then ok(Paid) else error(Forbidden))
  else if event = Shipped then (if state = Paid then ok(Shipped) else error(Forbidden))
  else if state = Cancelled then error(Forbidden) else ok(Cancelled)
}
''')
p("p16b_approval_flow","second draft","Same program as p16_approval_flow, contract written as one if-chain.",
Review='''module Review;
record Doc { author: I32, first: I32, published: Bool }
fn approve(doc: Doc, who: I32) -> Result<Doc, OwnWork, Twice, Closed>
  requires ids: doc.author > 0 and doc.first >= 0 and who > 0;
  ensures outcome: result = (if doc.published then error(Closed) else if who = doc.author then error(OwnWork)
    else if who = doc.first then error(Twice)
    else ok(Doc { author: doc.author, first: if doc.first = 0 then who else doc.first, published: doc.first != 0 }));
{
  if doc.published then error(Closed)
  else if who = doc.author then error(OwnWork)
  else if who = doc.first then error(Twice)
  else if doc.first = 0 then ok(Doc { author: doc.author, first: who, published: false })
  else ok(Doc { author: doc.author, first: doc.first, published: true })
}
''')
p("p13b_seat_table","second draft","Same program as p13_seat_table, contract written as one if-chain.",
Seats='''module Seats;
record Booking { quantite: I32, titulaire: I32 }
table Plan[2] of Booking;
fn book(plan: Plan, seat: I32, count: I32, holder: I32) -> Result<Plan, Invalid, Doublon, Pleine>
  ensures inserted: result = (if count <= 0 then error(Invalid) else case table_insert[plan, seat, count, holder] {
      ok(bind expected) => ok(expected);
      error(Doublon) => error(Doublon);
      error(Pleine) => error(Pleine);
    });
{
  if count <= 0 then error(Invalid)
  else case table_insert[plan, seat, count, holder] {
    ok(bind updated) => ok(updated);
    error(Doublon) => error(Doublon);
    error(Pleine) => error(Pleine);
  }
}
''')
p("p12b_fee_monotonic","second draft","Same property with a two-band table.",
Monotonic='''module Monotonic;
fn fee(grams: I32) -> I32
  ensures table: result = (if grams <= 1000 then 450 else 1100);
{
  if grams <= 1000 then 450 else 1100
}
fn heavierNeverCheaper(a: I32, b: I32) -> Bool
  requires order: a <= b;
  ensures holds: result = true;
{
  fee(a) <= fee(b)
}
''')

# Pairs for diff: the baseline is one of the programs above, the proposal edits it.
D = {}
def d(name, base, intent, edits, files=None):
    D[name] = (base, intent, edits)
d("d1_same_behaviour","p01_shipping_fee","Refactor with the same behaviour: surcharge pushed into each branch. Expected PROVED.",
  [("bind base = if grams <= Light then 400 else if grams <= Heavy then 800 else 1500;\n    ok(if express then base + 500 else base)",
    "if grams <= Light then ok(if express then 900 else 400)\n    else if grams <= Heavy then ok(if express then 1300 else 800)\n    else ok(if express then 2000 else 1500)")])
d("d2_broken_boundary","p04_ticket_category","The edit moves the senior boundary in the code only. Expected REFUTED.",
  [("else if age < 65 then","else if age <= 65 then")])
d("d3_weakened_contract","p09_rate_limiter","The edit drops one promise and breaks it. Expected REFUTED.",
  [("  ensures full: (window = state.window and state.used = Quota) implies result = error(Exhausted);\n",""),
   ("else error(Exhausted)","else ok(state)")])
d("d4_changed_price","p04_ticket_category","Price change in code and contract together. A change of behaviour: expected not PROVED.",
  [("result = ok(700)","result = ok(800)"),("else ok(700)","else ok(800)")])

d("e1_same_behaviour","p01b_shipping_fee","d1 on the second draft. Expected PROVED.", D["d1_same_behaviour"][2])
d("e2_broken_boundary","p04b_ticket_category","d2 on the second draft. Expected REFUTED.", D["d2_broken_boundary"][2])
d("e3_weakened_contract","p10_withdrawal_overflow","The overflow is fixed by bounding the amount: a repair. Expected PROVED or a reported change.",
  [("requires positive: amount > 0;","requires positive: amount > 0 and amount <= Limit;")])
d("e4_changed_price","p14_stock_transfer","A new refusal case in code and contract. Expected not PROVED.",
  [("amount <= 0 or amount > stock.source","amount <= 1 or amount > stock.source"),("amount > 0 and amount <= stock.source","amount > 1 and amount <= stock.source")])

def write(root):
    for name,(kind,intent,files) in P.items():
        os.makedirs(f"{root}/{name}")
        for mod,text in files.items():
            open(f"{root}/{name}/{mod}.pdl","w").write(text)
    for name,(base,intent,edits) in D.items():
        os.makedirs(f"{root}/{name}")
        for mod,text in P[base][2].items():
            for old,new in edits:
                assert old in text,(name,old)
                text = text.replace(old,new)
            open(f"{root}/{name}/{mod}.pdl","w").write(text)
