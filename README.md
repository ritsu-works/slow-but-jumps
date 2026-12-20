# Slow growth and unavoidable jumps

[Read the four-page preprint](paper/SlowButJumps.pdf) · [Lean theorem](Kimberling23.lean#L1310) · [Reproduce the check](#reproduce-the-check) · [한국어 요약](#한국어-요약)

How slowly can a recurrent subsequence grow if it must still more than double infinitely often?

For a real number $r>1$, take the terms $\lfloor mr\rfloor$ for positive integers $m$. Call an infinite subsequence a **witness** if its values satisfy a homogeneous linear recurrence of positive order with constant real coefficients. The selected indices must increase strictly.

**Theorem.** Uncountably many slopes $r$ between 3 and 4 have both properties below.

1. Given any $s>1$, there are a witness $u$ and a constant $C>0$ such that $u_n\le Cs^n$ for every $n\ge 0$. One can use a monic recurrence with integer coefficients.
2. Every witness $v$ for that same slope satisfies $v_{n+1}>2v_n$ infinitely often.

The choice of $u$ and $C$ can depend on $s$. Even a witness chosen for $s=1.01$ must make infinitely many jumps by a factor greater than two.

## Proof in brief

Let the reciprocal slope have a decimal expansion starting with 0.2 and continuing with any string of 7s and 8s. Powers of ten then lie uniformly inside the floor intervals. A small shift obtained by rational approximation inserts arithmetic blocks of length $d$. Their terms obey

$$
u_{d\ell+j}=A10^\ell+jh,\qquad
u_{n+2d}=11u_{n+d}-10u_n.
$$

The exponential rate is $10^{1/d}$. To see why every witness must jump for all but countably many of these slopes, fix a recurrent integer sequence with adjacent ratios bounded by two. Fixing its first realizing index leaves at most one reciprocal slope in the family. There are only countably many choices of sequence and initial index. Removing all of them, including witnesses obtained by discarding a finite prefix, leaves an uncountable set.

## Formalization

The [Lean source](Kimberling23.lean) also contains a separate characterization related to [Kimberling's Problem 23](https://faculty.evansville.edu/ck6/integer/unsolved.html). This note focuses on the growth theorem.

| Object | Role |
| --- | --- |
| [Recurrent](Kimberling23.lean#L45) | A nonzero polynomial in the forward shift annihilates the values. |
| [Slow](Kimberling23.lean#L799) | Existence of a witness for each exponential bound. |
| [Jumps and ContrastSet](Kimberling23.lean#L1212) | Infinitely many strict jumps for every witness at the same slope. |
| [slow_but_jumps](Kimberling23.lean#L1310) | The set satisfying both conditions in $(3,4)$ is uncountable. |

The paper gives exact decimal bounds and a general eventual ratio lemma. The formal proof uses relaxed constants and a countability result for each fixed reciprocal cutoff. The slope-dependent limsup deduction and the chart are mathematical exposition outside the formal theorem.

## Reproduce the check

Use Git, Bash and [elan](https://github.com/leanprover/elan). Start at the project root on Linux. The first run downloads Lean and the mathlib cache.

```sh
sha256sum --check --strict SHA256SUMS
lake update
lake exe cache get
lake env bash check.sh
```

- Lean 4.33.1 and [mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) are pinned.
- [check.sh](check.sh) recompiles the source into a fresh temporary directory. [Replay.lean](Replay.lean) replays its safe declarations against the imported environment in the Lean kernel and checks the axioms of six named results.
- The [verification log](evidence/verification-2026-12-21.log) records 175 safe declarations for `Kimberling23`. The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The logged run used the official Lean 4.33.1 release with the pinned mathlib cache on Linux and an explicit `LEAN_PATH` for `bash check.sh`. The commands above use Lake to set that search path.

To rebuild the paper, run `xelatex SlowButJumps.tex` twice from [paper/](paper/). The vector figure is included. To regenerate it, run `python3 blocks.py` with ReportLab 4 installed.

## Context and attribution

- Clark Kimberling, [Problem 23, Special Numbers](https://faculty.evansville.edu/ck6/integer/unsolved.html).
- [z0lw/kimberling-23](https://github.com/z0lw/kimberling-23/tree/3dcdfa8222dcacb7bf039f4974e475f19fb152be) contains a prior solution and Lean formalization of the original classification. The structural results discuss geometric subsequences and the extraction of doubling witnesses.
- C. Badea, V. Devinck and S. Grivaux, [Proposition 1.4](https://arxiv.org/abs/1905.09592). The proof adapts their separation idea to two reciprocal slopes.

At the direction of **ritsu-works**, OpenAI's ChatGPT developed the argument, formalization and text. This is a preprint. Priority, external peer review and prize adjudication are unconfirmed.

## 한국어 요약

$3<r<4$인 비가산 개의 실수에 대해, $\lfloor mr\rfloor$에서 성장률 상한을 원하는 만큼 1에 가깝게 낮춘 선형 점화 부분수열을 고를 수 있다. 그런데 같은 $r$에서 어떤 선형 점화 부분수열을 고르더라도, 다음 항이 앞 항의 두 배를 초과하는 순간이 무한히 많다. 성장률 상한을 바꿀 때마다 부분수열과 상수도 달라질 수 있다.

킴벌링 23번의 원래 분류 문제에는 앞선 공개 풀이가 있다. 이 글은 부분수열의 성장과 인접한 두 항의 비율을 다룬다. 최초성이나 수상 여부에 대한 외부 판정은 없다.
