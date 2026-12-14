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

## Source attribution

Authors: Paul Erdős, Moshe Rosenfeld

Location: Section 4, printed pages 356–358, Proposition 4.2 and the discussion after Proposition 4.3 on obtaining more than four small differences. See also the separate sharpness formulation in the Formal Conjectures variant rosenfeld_4.

Erdős and Rosenfeld constructed infinitely many integers with four distinct positive small factor differences. In July 2026, m-czech gave a Pell family with five divisors in the strict window for the fixed coefficient 31. The linked Lean theorem establishes a five-divisor witness family with fixed coefficient 40, which refutes the assertion that four is greatest.

Previous manuscript commit: `1e23f6a1bc15ea501a4db7a85924ba662adc7fe6`

## 中文题名

平方根右侧四次根窗口内的最优因子数是四吗（Erdős 第 887 题）

## 中文题面

若存在一个实常数 $C>0$，使无穷多个正整数 $n$ 在开区间 $(\sqrt n,\sqrt n+C\sqrt[4]{n})$ 内各有至少 $K$ 个不同的正因子，就称非负整数 $K$ 可达。$4$ 是最大的可达整数吗？等价地，$4$ 是否可达，且每个可达的 $K$ 都满足 $K\le 4$？

## 中文假设

系数 $C$ 可以依赖 $K$，并对无穷多个见证整数 $n$ 保持固定。每个因子 $d$ 只计一次，且须满足 $d\mid n$ 和 $\sqrt n<d<\sqrt n+C\sqrt[4]{n}$。

## 中文来源说明

Paul Erdős 与 Moshe Rosenfeld，《整数的因子差集合》，《Acta Arithmetica》第 79 卷（1997 年），第 353–359 页，第 4 节，尤其是印本第 358 页命题 4.3 后的讨论。开区间表述见 Erdős Problems 第 887 题的四因子最优性子问及 Formal Conjectures 的对应变体。
