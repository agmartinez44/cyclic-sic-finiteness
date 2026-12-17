# Does the formal statement answer the question?

Read [Theorem 1.1](boundedness.pdf#page=2) alongside the definitions below. All line numbers refer to the unchanged [BoundedFlat.lean](BoundedFlat.lean) or the [TeX source](boundedness.tex). Searching for a declaration name also works.

## Start with the quantifiers

At Lean lines 3622–3624, in namespace `WH10`, the main statement is

~~~lean
theorem geometric_boundedness (d : ℕ) [NeZero d] :
    {S : Set (Submodule ℂ (Vec d)) | Geometric S}.Finite ↔ d ≠ 3 := by
  rw [geometric_eq, cyclic_boundedness]
~~~

Fix any positive integer dimension. The objects in this set are **unordered sets of lines** in the given coordinates. Each line already forgets the overall phase of its representative. There is no further quotient by rotations of the coordinate system or other equivalences. The implication from d ≠ 3 to finiteness is Conjecture 2.6. Zero solutions are allowed. The converse adds infinitude at d = 3. It does not assert pairwise inequivalence of all the displayed orbits.

1. At 3547–3553, `Geometric` requires exactly d² members, a unit spanning vector for every member, the specified squared overlap for every pair of unit representatives of different members, and reachability by generator words. Because d² is positive, the set cardinality condition excludes infinite sets under Lean's `ncard` convention.
2. At 3405–3531, `Word` uses the shift, clock, central scalar and their inverses. At 3583–3624 the size and reachability conditions give equality with a full orbit. An unordered set cannot pass just by sitting inside an orbit.
3. At 3649–3659, `Review10.angleTest` uses only unit length and the off-origin equations. Its translate at coordinate k is ζ^(bk) x(k−a). The paper uses ζ^(b(k−a)) x(k−a). The quotient of the two phase factors is ζ^(ab), independent of k. Lines and squared angles agree. See `Review10.scalar`, `angle_iff`, `sets_eq` and `boundedness` through 3712. The two formulations share the proof.
4. In dimension three the paper varies a phase on the unit circle. Lines 3286–3392 use the injective family (r+i)/(r−i) for real r. Infinitely many starting lines suffice because one orbit has only nine lines. Dimension one is handled at 3105.

## Where the proof can be challenged

| Paper | Formal landmarks and questions for reviewers |
|---|---|
| §§1–2, TeX 67–269 | See 995–1156 and 1425–1877 for the character, displacements, overlaps, `Fid` and frame identities. Check the adjoint phase and the correction at the identity label. The covector is the same vector's Hermitian adjoint. |
| §3 and Theorem 1.2 | See 31–994 and `WH10.Fid.noSecondOrder` at 2704. The correction need only be perpendicular to the starting vector. Check that the normal pairing kills **every** such correction. The relative bound and asymptotic statement are at 3761 and 3842. The finite function norm in Lean is the maximum norm, while §1 uses a Euclidean norm. For d² entries, max ≤ Euclidean ≤ d times max. This preserves the local assertion with unspecified constants. |
| §4, TeX 453–586 | See 1157–1424 and 1878–1971. The paper averages along a circle. Lean proves the needed projection identities algebraically on tensor columns. Check the normalization yielding four times the rank equal to d(d+1). |
| §5, TeX 587–678 | See 1972–2718. In even dimension the rank must satisfy a divisibility law. In odd dimension check the signed convolution, halving modulo d, integral scaling and **both** interchange symmetries. The determinant argument gives rank at most d, including for odd composite d. The swap J satisfies JP = PJ = P. Commutation alone would not suffice. |
| §6, TeX 679–851 | See isolation and compactness at 2719–3135, then `lines_iff` and `cyclic_boundedness` at 3385–3392. For d ≠ 3 the algebraicity conclusions are at 4478–4498. They concern ratios, projector entries and a choice of unit representative. An arbitrary phase need not be algebraic. |
| Other corollaries | See `Fid.quadraticNormal` and `Fid.pythagoras` at 5484–5510. For the global error bound, `loss` is squared chordal distance. Combine `closestBound`, `emptyGap`, `Fid.forward` and `uniqueNear`. The sharper upper constant follows from `Fid.forward` at 5225. |

A possible first-order tangent is allowed. The argument does not classify all SICs with unrestricted symmetries, prove general existence, compute the exact number of classes or settle the dimension of the complexified locus with independent vector and covector.

## From the orbit to the measurement

[Kopp and Lagarias, v4](https://arxiv.org/html/2407.08048v4#S2.SS1) define SICs using rank-one projections. For a unit representative x, its projector xx† determines the line and ignores overall phase. The sum of the orbit projectors is dI. Summing over clock powers removes the off-diagonal entries by character orthogonality. Summing over shifts then gives d in every diagonal entry. Dividing the projectors by d produces a measurement. Pairing the sum with the initial projector shows that a common squared angle c satisfies 1 + (d² − 1)c = d, hence c = 1/(d + 1) for d > 1. There are no distinct pairs at d = 1.

The word “cyclic” refers to the translation group ℤ/dℤ. The central scalar is −exp(πi/d), also in even dimensions. Commuting the clock and shift changes a word by a power of its square. Thus on lines at most d² labels occur. A transitive set of d² different lines fills that orbit. This rules out a loss from proper suborbits and makes the formal predicate equivalent to the article’s line description. The step from published language to Lean is a mathematical identification for readers to audit.

## Related work

[Kopp and Lagarias, §2.1](https://arxiv.org/html/2407.08048v4#S2.SS1) report cases 1, 2, 4, 5 and 6, with unpublished computer calculations for 4–6. Compare [Bruzda, Goyeneche and Życzkowski, Proposition 3](https://arxiv.org/pdf/1704.04609#page=5) for first-order tests on examples, and [Ostrovskyi and Yakymenko, Proposition 2](https://arxiv.org/pdf/1911.05437v2#page=3) for the tensor-square moment identity.

[Liuning Peng’s *Finiteness of flat rays for fixed finite Weyl systems*](https://gist.github.com/Magicalliuning/e61f72af2e1474e2e7bf389f8df9084b/3f9d6b7c40ad8dc68e2b015877617bd3a13b23f5), dated 15 December 2026, has substantial overlap. The following comparison concerns that specific revision.

| Question | Peng, Theorem 1 | This paper |
|---|---|---|
| Which systems? | Fixed finite abelian shifts G of order q and their characters, up to scalar phases | Fixed cyclic shifts and clock in dimension d |
| Which orders? | q ≡ 1 or 2 mod 4, even q with cyclic Sylow 2-subgroup, a p-group for p ≥ 5, or odd q with a prime divisor ≡ 1 mod 4 | All positive d except 3 for finiteness, plus infinitude at 3 |
| What conclusion? | Finitely many physical rays and algebraic projector entries under those conditions | Finitely many physical lines and actual SIC sets outside 3, algebraicity and a residual estimate when a solution exists |
| Shared mechanism | A regular arc leads via Fourier support to an invariant tensor space of dimension q(q+1)/4 | A nontrivial second-order deformation forces an exact circle. A tensor average gives a projection of rank d(d+1)/4 |
| What obstructs the rank? | Divisibility by the size of 2G and additional Fourier zeros in odd order | Even-order commutation, then integral convolution parity and symmetry of rows and columns in odd order |
| Formal scope | The supplied Lean file covers six local implications, according to the manuscript and file. No replay of that code is claimed | The end-to-end fixed cyclic finiteness statement has been checked in Lean 4.24.0 |

For example, Peng's criteria include every even cyclic order and also 21 by its residue modulo four. They leave 27 and 63 outside their scope. The required ranks there would be 189 and 1,008. Both exceed the respective bounds of 27 and 63 from §5. These comparisons do not settle priority or independent discovery.

[Run the checks](REPLAY.md) · [Return to the file guide](README.md)
