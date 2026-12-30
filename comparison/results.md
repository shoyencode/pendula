# Results

Exit code, median seconds and peak MiB. `*` marks an answer that differs from the
compiled official checker's. Full data: `results.json`.

| Case | Command | Official answer (compiled) | off. int. | off. comp. | K/2 int. | K/2 comp. | fixed int. | fixed comp. |
|---|---|---|---|---|---|---|---|---|
| `p01_shipping_fee` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.30 / 715 | 2 / 0.04 / 66 | 2 / 0.40 / 728 | 2 / 0.06 / 68 |  |  |
| `p02_loyalty_discount` | verify | PROVED | 0 / 1.62 / 1671 | 0 / 0.71 / 494 | 0 / 1.04 / 766 | 0 / 0.13 / 68 |  |  |
| `p03_coupon_floor` | verify | REFUTED P1102 POSTCONDITION | 1 / 1.05 / 1638 | 1 / 0.23 / 443 | 1 / 1.45 / 763 | 1 / 0.14 / 68 |  |  |
| `p04_ticket_category` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 750 | 2 / 0.04 / 65 | 2 / 0.36 / 763 | 2 / 0.06 / 67 |  |  |
| `p05_loan_boundary` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 750 | 2 / 0.04 / 66 | 2 / 0.37 / 763 | 2 / 0.06 / 68 |  |  |
| `p06_opening_hours` | verify | PROVED | 0 / 1.40 / 1700 | 0 / 0.55 / 505 | 0 / 1.77 / 761 | 0 / 0.16 / 67 |  |  |
| `p07_meeting_overlap` | verify | REFUTED P1102 POSTCONDITION | 1 / 1.10 / 1645 | 1 / 0.26 / 453 | 1 / 2.04 / 763 | 1 / 0.18 / 67 |  |  |
| `p08_shift_duration` | verify | PROVED | 0 / 1.07 / 1638 | 0 / 0.27 / 440 | 0 / 0.66 / 764 | 0 / 0.07 / 69 |  |  |
| `p09_rate_limiter` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.29 / 751 | 2 / 0.04 / 65 | 2 / 0.38 / 761 | 2 / 0.06 / 68 |  |  |
| `p10_withdrawal_overflow` | verify | REFUTED P1103 OVERFLOW | 1 / 1.10 / 1646 | 1 / 0.26 / 457 | 1 / 0.97 / 764 | 1 / 0.10 / 67 |  |  |
| `p11_bounds_only` | verify | REFUTED P1001 NON_UNIQUE | 1 / 1.03 / 1627 | 1 / 0.20 / 433 | 1 / 0.54 / 764 | 1 / 0.07 / 70 |  |  |
| `p12_fee_monotonic` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 750 | 2 / 0.04 / 66 | 2 / 0.37 / 762 | 2 / 0.06 / 68 |  |  |
| `p13_seat_table` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 750 | 2 / 0.04 / 65 | 2 / 0.36 / 763 | 2 / 0.06 / 68 |  |  |
| `p14_stock_transfer` | verify | PROVED | 0 / 1.34 / 1682 | 0 / 0.47 / 491 | 0 / 1.05 / 764 | 0 / 0.11 / 65 |  |  |
| `p15_order_states` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.29 / 745 | 2 / 0.04 / 62 | 2 / 0.36 / 757 | 2 / 0.06 / 68 |  |  |
| `p16_approval_flow` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 745 | 2 / 0.04 / 64 | 2 / 0.36 / 755 | 2 / 0.06 / 68 |  |  |
| `p17_never_odd` | verify | INDETERMINATE P1201 OPEN NO_DERIVATION | 2 / 1.05 / 1631 | 2 / 0.20 / 437 | 2 / 0.48 / 764 | 2 / 0.07 / 68 |  |  |
| `p18_account_checks` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.38 / 1703 | 2 / 0.52 / 507 | 2 / 1.31 / 763 | 2 / 0.13 / 67 |  |  |
| `p19_cart_extras` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 750 | 2 / 0.04 / 62 | 2 / 0.36 / 762 | 2 / 0.06 / 67 |  |  |
| `p20_missing_guard` | verify | REFUTED P1101 PRECONDITION | 1 / 1.15 / 1636 | 1 / 0.29 / 439 | 1 / 0.71 / 764 | 1 / 0.09 / 69 |  |  |
| `p21_clashing_rules` | verify | REFUTED P1003 CONTRADICTORY_POST P1102 POSTCONDITION | 1 / 1.13 / 1646 | 1 / 0.28 / 457 | 1 / 0.65 / 764 | 1 / 0.09 / 68 |  |  |
| `p22_impossible_precondition` | verify | REFUTED P1002 EMPTY_DOMAIN | 1 / 1.06 / 1627 | 1 / 0.20 / 433 | 1 / 0.38 / 764 | 1 / 0.06 / 68 |  |  |
| `p23_invoice_lines` | verify | INDETERMINATE P1900 IO [Invoice.pdl:2:10: READER_VECTOR_UNSUPPORTED: vecteur expérimental] | 2 / 0.28 / 750 | 2 / 0.04 / 65 | 2 / 0.37 / 762 | 2 / 0.06 / 68 |  |  |
| `p24_late_fee` | verify | INDETERMINATE P1900 IO [LateFee.pdl:6:3: READER_ITERATE_UNSUPPORTED: parcours expérimental] | 2 / 0.28 / 750 | 2 / 0.04 / 65 | 2 / 0.36 / 762 | 2 / 0.06 / 68 |  |  |
| `d1_same_behaviour` | diff | INDETERMINATE P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.38 / 763 | 2 / 0.06 / 67 |  |  |
| `d1_same_behaviour-mutation` | mutations | INDETERMINATE LIMIT P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 66 | 2 / 0.38 / 740 | 2 / 0.06 / 68 |  |  |
| `d2_broken_boundary` | diff | INDETERMINATE P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.39 / 742 | 2 / 0.06 / 68 |  |  |
| `d2_broken_boundary-mutation` | mutations | INDETERMINATE LIMIT P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.39 / 740 | 2 / 0.06 / 68 |  |  |
| `d3_weakened_contract` | diff | INDETERMINATE P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.38 / 740 | 2 / 0.06 / 67 |  |  |
| `d3_weakened_contract-mutation` | mutations | INDETERMINATE LIMIT P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.37 / 738 | 2 / 0.06 / 67 |  |  |
| `d4_changed_price` | diff | INDETERMINATE P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.37 / 740 | 2 / 0.06 / 68 |  |  |
| `d4_changed_price-mutation` | mutations | INDETERMINATE LIMIT P1201 SYMBOLIC_LIMIT |  | 2 / 0.04 / 65 | 2 / 0.37 / 738 | 2 / 0.06 / 67 |  |  |
| `ex-demo` | verify | REFUTED P1001 NON_UNIQUE | 1 / 1.56 / 1666 | 1 / 0.54 / 475 | 1 / 1.11 / 763 | 1 / 0.11 / 68 |  |  |
| `ex-stock` | verify | PROVED | 0 / 1.19 / 1650 | 0 / 0.34 / 457 | 0 / 0.59 / 764 | 0 / 0.07 / 68 |  |  |
| `ex-noyau-all` | verify | INDETERMINATE P1900 IO [Circuit.pdl:8:8: READER_VECTOR_UNSUPPORTED: vecteur expérimental] | 2 / 0.32 / 752 | 2 / 0.04 / 69 | 2 / 0.41 / 764 | 2 / 0.06 / 70 |  |  |
| `ex-noyau-decision` | verify | PROVED | 0 / 1.61 / 1675 | 0 / 0.74 / 482 | 0 / 2.28 / 763 | 0 / 0.20 / 67 |  |  |
| `ex-noyau-opcodes` | verify | PROVED | 0 / 2.78 / 1735 | 0 / 1.75 / 514 | 0 / 4.61 / 763 | 0 / 0.44 / 69 |  |  |
| `ex-noyau-naturals` | verify | REFUTED P1001 NON_UNIQUE | 1 / 3.10 / 1716 | 1 / 2.10 / 532 | 1 / 4.29 / 765 | 1 / 0.34 / 70 |  |  |
| `ex-noyau-blocks` | verify | PROVED | 0 / 1.30 / 1645 | 0 / 0.33 / 465 | 0 / 0.78 / 764 | 0 / 0.08 / 68 |  |  |
| `ex-precise` | verify | PROVED | 0 / 1.79 / 1683 | 0 / 0.95 / 491 | 0 / 1.67 / 758 | 0 / 0.14 / 68 |  |  |
| `ex-records` | verify | PROVED | 0 / 1.59 / 1663 | 0 / 0.53 / 479 | 0 / 1.18 / 763 | 0 / 0.12 / 70 |  |  |
| `ex-tables` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.92 / 1717 | 2 / 0.95 / 522 | 2 / 5.18 / 765 | 2 / 0.41 / 70 |  |  |
| `ex-transitions` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.32 / 750 | 2 / 0.04 / 67 | 2 / 0.43 / 762 | 2 / 0.07 / 67 |  |  |
| `ex-certificates-maximum` | verify | CERT_REJECTED P1203 CERT_REJECTED [FORMAT] | 3 / 0.29 / 748 | 3 / 0.04 / 65 | 3 / 0.38 / 761 | 3 / 0.06 / 67 |  |  |
| `size-functions-50` | verify | PROVED | 0 / 5.57 / 1635 | 0 / 4.08 / 443 | 0 / 11.26 / 769 | 0 / 0.73 / 73 |  |  |
| `size-functions-200` | verify | INDETERMINATE P1201 KERNEL_STEPS | 2 / 18.10 / 1636 | 2 / 15.93 / 452 | 0 / 34.43 / 778 \* | 0 / 2.77 / 77 \* |  |  |
| `size-functions-250` | verify | INDETERMINATE P1201 KERNEL_STEPS | 2 / 16.18 / 1638 | 2 / 14.76 / 452 | 0 / 43.54 / 775 \* | 0 / 3.68 / 78 \* |  |  |
| `size-functions-1200` | verify | INDETERMINATE P1201 KERNEL_STEPS | 2 / 20.09 / 1655 | 2 / 20.31 / 442 | 2 / 196.35 / 777 \* | 2 / 12.30 / 104 \* |  |  |
| `size-functions-1400` | verify | INDETERMINATE P1201 KERNEL_STEPS | 2 / 18.43 / 1649 | 2 / 15.63 / 471 | 2 / 188.28 / 791 \* | 2 / 15.55 / 108 \* |  |  |
| `size-tiers-8` | verify | PROVED | 0 / 2.12 / 1741 | 0 / 1.10 / 568 | 0 / 1.49 / 765 | 0 / 0.14 / 64 |  |  |
| `size-tiers-16` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 753 | 2 / 0.04 / 65 | 2 / 0.37 / 761 | 2 / 0.06 / 64 |  |  |
| `size-tiers-24` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.29 / 750 | 2 / 0.04 / 65 | 2 / 0.36 / 762 | 2 / 0.06 / 63 |  |  |
| `size-tiers-48` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.29 / 751 | 2 / 0.04 / 65 | 2 / 0.38 / 763 | 2 / 0.05 / 65 |  |  |
| `size-tiers-64` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.29 / 752 | 2 / 0.04 / 65 | 2 / 0.37 / 761 | 2 / 0.06 / 65 |  |  |
| `size-flags-4` | verify | PROVED | 0 / 1.34 / 1661 | 0 / 0.41 / 474 | 0 / 1.32 / 763 | 0 / 0.13 / 68 |  |  |
| `size-flags-7` | verify | PROVED | 0 / 1.76 / 1727 | 0 / 0.78 / 533 | 0 / 4.12 / 763 | 0 / 0.36 / 68 |  |  |
| `size-flags-8` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.30 / 1673 | 2 / 0.37 / 483 | 2 / 0.93 / 764 | 2 / 0.10 / 69 |  |  |
| `size-flags-9` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.28 / 1687 | 2 / 0.43 / 497 | 2 / 1.09 / 764 | 2 / 0.11 / 67 |  |  |
| `p01b_shipping_fee` | verify | PROVED | 0 / 1.50 / 1685 | 0 / 0.69 / 508 | 0 / 1.05 / 759 | 0 / 0.11 / 67 |  |  |
| `p04b_ticket_category` | verify | PROVED | 0 / 1.32 / 1675 | 0 / 0.47 / 489 | 0 / 0.76 / 764 | 0 / 0.09 / 68 |  |  |
| `p05b_loan_boundary` | verify | REFUTED P1102 POSTCONDITION P1201 OPEN BRANCH_LIMIT | 1 / 1.06 / 1630 | 1 / 0.20 / 433 | 1 / 1.19 / 763 | 1 / 0.12 / 68 |  |  |
| `p09b_rate_limiter` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.18 / 1650 | 2 / 0.30 / 462 | 2 / 0.64 / 764 | 2 / 0.08 / 67 |  |  |
| `p15b_order_states` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.04 / 1629 | 2 / 0.20 / 437 | 2 / 0.42 / 764 | 2 / 0.06 / 67 |  |  |
| `p16b_approval_flow` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.11 / 1636 | 2 / 0.22 / 446 | 2 / 0.51 / 764 | 2 / 0.09 / 68 |  |  |
| `p13b_seat_table` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.22 / 1645 | 2 / 0.32 / 453 | 2 / 0.84 / 766 | 2 / 0.11 / 70 |  |  |
| `p12b_fee_monotonic` | verify | PROVED | 0 / 1.26 / 1663 | 0 / 0.53 / 479 | 0 / 0.62 / 757 | 0 / 0.07 / 67 |  |  |
| `e1_same_behaviour` | diff | PROVED |  | 0 / 1.33 / 501 | 0 / 2.39 / 755 | 0 / 0.27 / 68 |  |  |
| `e1_same_behaviour-mutation` | mutations | PROVED |  | 0 / 1.67 / 504 | 0 / 3.20 / 756 | 0 / 0.27 / 67 |  |  |
| `e2_broken_boundary` | diff | REFUTED P2002 COMP-2 |  | 1 / 0.72 / 489 | 1 / 1.44 / 757 | 1 / 0.14 / 68 |  |  |
| `e2_broken_boundary-mutation` | mutations | REFUTED P1201 OPEN BRANCH_LIMIT P2002 COMP-2 P2005 REVERSE-2 |  | 1 / 0.76 / 488 | 1 / 1.74 / 755 | 1 / 0.16 / 70 |  |  |
| `e3_weakened_contract` | diff | REFUTED P1103 OVERFLOW P2004 NOT_TOTAL |  | 1 / 0.40 / 462 | 1 / 1.18 / 756 | 1 / 0.12 / 69 |  |  |
| `e3_weakened_contract-mutation` | mutations | REFUTED P1103 OVERFLOW P2004 NOT_TOTAL |  | 1 / 0.39 / 461 | 1 / 1.18 / 754 | 1 / 0.12 / 68 |  |  |
| `e4_changed_price` | diff | REFUTED P2002 COMP-2 |  | 1 / 0.79 / 499 | 1 / 2.41 / 756 | 1 / 0.21 / 68 |  |  |
| `e4_changed_price-mutation` | mutations | REFUTED P2002 COMP-2 P2005 REVERSE-2 P2006 BEHAVIOR |  | 1 / 0.85 / 500 | 1 / 3.70 / 756 | 1 / 0.31 / 67 |  |  |
| `size-clauses-1` | verify | PROVED | 0 / 1.40 / 1637 | 0 / 0.24 / 443 | 0 / 0.55 / 764 | 0 / 0.07 / 67 |  |  |
| `size-clauses-2` | verify | PROVED | 0 / 1.38 / 1689 | 0 / 0.46 / 501 | 0 / 1.04 / 764 | 0 / 0.11 / 67 |  |  |
| `size-clauses-3` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.03 / 1635 | 2 / 0.22 / 445 | 2 / 0.42 / 764 | 2 / 0.06 / 67 |  |  |
| `size-clauses-4` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.11 / 1653 | 2 / 0.28 / 461 | 2 / 0.55 / 764 | 2 / 0.07 / 68 |  |  |
| `size-clauses-5` | verify | INDETERMINATE P1201 OPEN BRANCH_LIMIT | 2 / 1.39 / 1695 | 2 / 0.47 / 503 | 2 / 0.95 / 764 | 2 / 0.11 / 68 |  |  |
| `size-clauses-6` | verify | INDETERMINATE P1201 SYMBOLIC_LIMIT | 2 / 0.28 / 750 | 2 / 0.04 / 65 | 2 / 0.35 / 762 | 2 / 0.05 / 68 |  |  |
| `long-exponents-1` | verify | CERT_REJECTED P1203 CERT_REJECTED [FORMAT] | 3 / 2.75 / 753 | 3 / 2.38 / 70 | 3 / 0.36 / 723 \* | 3 / 0.06 / 68 \* | 3 / 0.28 / 714 | 3 / 0.04 / 65 |
| `long-exponents-5` | verify | CERT_REJECTED P1203 CERT_REJECTED [FORMAT] | 3 / 12.65 / 721 | 3 / 12.80 / 69 | 3 / 0.39 / 723 \* | 3 / 0.05 / 68 \* | 3 / 0.27 / 712 | 3 / 0.04 / 65 |
| `long-exponents-40` | verify | CERT_REJECTED P1203 CERT_REJECTED [FORMAT] | 3 / 100.06 / 726 | 3 / 101.94 / 72 | 3 / 0.38 / 723 \* | 3 / 0.08 / 67 \* | 3 / 0.35 / 712 | 3 / 0.04 / 65 |
| `long-digits-400000` | verify | CERT_REJECTED P1203 CERT_REJECTED [FORMAT] | 3 / 62.23 / 725 | 3 / 48.81 / 77 | 3 / 0.55 / 725 \* | 3 / 0.07 / 69 \* | 3 / 0.47 / 712 | 3 / 0.04 / 66 |
| `long-digits-21` | verify | CERT_REJECTED P1203 CERT_REJECTED [FORMAT] | 3 / 0.29 / 714 | 3 / 0.05 / 62 | 3 / 0.37 / 723 \* | 3 / 0.06 / 67 \* | 3 / 0.29 / 712 | 3 / 0.04 / 65 |

## Answers that differ

- `size-functions-200`, k2-interpreted: exit 0, PROVED
- `size-functions-200`, k2-compiled: exit 0, PROVED
- `size-functions-250`, k2-interpreted: exit 0, PROVED
- `size-functions-250`, k2-compiled: exit 0, PROVED
- `size-functions-1200`, k2-interpreted: exit 2, INDETERMINATE P1201 K2_PILOT_LIMIT [PILOT_STEPS]
- `size-functions-1200`, k2-compiled: exit 2, INDETERMINATE P1201 K2_PILOT_LIMIT [PILOT_STEPS]
- `size-functions-1400`, k2-interpreted: exit 2, INDETERMINATE P1201 K2_PILOT_LIMIT [PILOT_STEPS]
- `size-functions-1400`, k2-compiled: exit 2, INDETERMINATE P1201 K2_PILOT_LIMIT [PILOT_STEPS]
- `long-exponents-1`, k2-interpreted: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-exponents-1`, k2-compiled: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-exponents-5`, k2-interpreted: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-exponents-5`, k2-compiled: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-exponents-40`, k2-interpreted: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-exponents-40`, k2-compiled: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-digits-400000`, k2-interpreted: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-digits-400000`, k2-compiled: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-digits-21`, k2-interpreted: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
- `long-digits-21`, k2-compiled: exit 3, CERT_REJECTED P1203 CERT_REJECTED [CERT_NUMBER]
