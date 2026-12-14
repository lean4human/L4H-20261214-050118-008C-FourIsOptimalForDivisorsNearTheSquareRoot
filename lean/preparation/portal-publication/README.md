# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is Four the Optimal Divisor Count in a Fourth-Root Window Above the Square Root? (Erdős Problem 887)

## Original statement

    Call a nonnegative integer $K$ attainable if there exists a real constant $C>0$ such that infinitely many positive integers $n$ have at least $K$ distinct positive divisors in the open interval $(\sqrt n,\sqrt n+C\sqrt[4]{n})$. Is $4$ the greatest attainable integer? Equivalently, is $4$ attainable and does every attainable $K$ satisfy $K\le 4$?

## Source or original work

    Paul Erdős and Moshe Rosenfeld, The factor-difference set of integers, Acta Arithmetica 79 (1997), 353–359, Section 4, especially the discussion after Proposition 4.3 on printed page 358. The open-interval formulation is the sharpness question associated with Erdős Problems 887 and the Formal Conjectures variant.

## Definitions and assumptions

    The coefficient $C$ may depend on $K$ and is fixed across the infinitely many witnesses $n$. A divisor $d$ is counted once and must satisfy $d\mid n$ and $\sqrt n<d<\sqrt n+C\sqrt[4]{n}$.
