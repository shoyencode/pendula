# Realistic programs

Nine programs from the study of issue 59, with the sizes and shapes that stopped at the former
limit of 4,096 reading steps. `TestRealisticPrograms.lean` pins the verdict of each one. Two of
them carry an intended bug: the loan refuses an income of exactly 2000 (`p05_loan_boundary`), and
the order machine cancels a shipped order (`p15_order_states`).
