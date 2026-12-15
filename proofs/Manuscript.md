# The last reversal with unary lengths

Michael S. Moniz | Solo Artificial Intelligence Laboratory | 14 December 2026

Preprint 1.0. See the contributions and verification statement on page 14.

Given k wall lengths, can two preparations attain all 2k − 3 reversals? Deciding this is strongly NP-complete. We also prove strong NP-completeness for positive-prefix alternating ordering on doubled lists.

**THEOREM 1    /    TWO PERMUTATIONS OF ONE LIST**  Strict interlacing is strongly NP-complete even for lists with exactly two entries equal to 2 and every other entry greater than 4. A YES instance of the reduction always has a witness with a shared middle and reversed ends.

### The decision problem

Let L be a list of k ≥ 2 positive integers. Choose two permutations a and c of its indexed entries. Let Aⱼ and Cⱼ be their respective sums through j, with A₀ = C₀ = 0. We require

Aⱼ < Cⱼ < Aⱼ₊₁     for every 1 ≤ j < k.          Aₖ = Cₖ = sum(L).

The two sets of running totals must take turns. Page 12 proves that this condition characterizes full attainment under the balance constraint. In the family of Theorem 1, the maximum is always either 2k − 4 or 2k − 3. Deciding which of these two values occurs is strongly NP-complete.

### A second decision problem

Take two copies of L and permute all entries freely. Starting with zero, subtract the previous result from each new entry. Can every intermediate result be positive and the last zero? Interlacing supplies such an order. The converse fails, and Theorem 4 establishes hardness separately.

### Why one small gap is enough

A gap of one can persist through any common middle of larger walls. This defeats an attempt to test each triple using another short wall. The construction here forces all encoded entries to be on their required sides before that gap can appear. The preceding inequalities then certify each triple separately.

| Question | Conclusion | Where |
| --- | --- | --- |
| Two orders of L | Strong NP-completeness, discrete reduction checked in Lean | 2–4 |
| One unrestricted order | Alternative proof of He’s Theorem 1 [3] | 5 |
| Must a witness have reversed ends? | No. A ten-wall counterexample | 6 |
| Does doubling imply interlacing? | No. A 26-wall counterexample checked in Lean | 7 |
| Doubled lists in unary | Strong NP-completeness. Lean checks the reduction. | 8–10 |

Preprint 1.0    •    14 December 2026    •    Proof scope and model on pp. 11–12. Sources and AI contributions on p. 14.

## Encode a sequence of exact fills

Start with an instance of 3-Partition [4]. There are 3m positive integer items xᵢ with m ≥ 1, a positive integer target b, and the promises

b/4 < xᵢ < b/2,              Σ xᵢ = mb.

The question is whether we can divide the items into m triples of sum b. Add m signed steps −b, called resets, to the 3m items. An ordering with every running sum in [0,b] exists exactly when the triples exist. A reset can occur only at b and returns the sum to zero. No positive step can follow the last reset because the total is zero. The size bounds force each group to have three items. Conversely, follow each triple by a reset. This is the inventory argument of [5].

### Replace signed steps by positive lengths

n = 4m,         D = 30n,         H = 10n + 2,         X = Db + H.

Write P for n copies of X. For ε equal to 0 or 1, define Y(ε) using the following n entries. Mark one reset special. Any reset may take that role before encoding.

| Count | Underlying step | Length contributed to Y(ε) |
| --- | --- | --- |
| 3m | Item xᵢ | X + Dxᵢ + 3 |
| m − 1 | Ordinary reset −b | H + 3 |
| 1 | Special reset −b | H + 3 − 3n + ε = 7n + 5 + ε |

The sum is nX + ε. Every entry of Y(ε) exceeds 4, differs from X and is at most 2X. For any order q of this list, let pᵢ be its raw signed sum through i and hᵢ indicate whether the special reset has appeared. Its excess over i copies of X is

δᵢ = q₁ + ⋯ + qᵢ − iX = Dpᵢ + 3(i − nhᵢ) + εhᵢ.

### Recover the signed sums

The part after Dpᵢ has magnitude at most 3n + 1. Since D > H + 3n + 1, a negative pᵢ makes δᵢ negative and pᵢ ≥ b + 1 makes δᵢ exceed X. Thus 0 ≤ δᵢ < X forces pᵢ into [0,b]. Conversely, a solution ordered with the special reset last has 0 < δᵢ < X at every nonempty proper prefix, since 3i < H. At the end δₙ = ε.

The same calculations apply to any positive items of size at most b with the correct total and any positive number of resets. In that setting the groups need not have size three. This observation will be used in the appendix.

## What a gap of one certifies

Use ε = 1. The input is the single list L formed by concatenating P, Y(1) and two entries equal to 2. Thus k = 2n + 2. Its total is 2nX + 5.

### Forward direction

Order the triples and resets as on page 2, with the special reset last, obtaining Q. Choose

a = (P, 2, 2, reverse Q),             c = (Q, 2, 2, P).

The first n gaps Cᵢ − Aᵢ are δᵢ. They are positive and smaller than the next entry of a, including δₙ = 1 just before the first 2. Both 2s preserve this gap. With j tail entries left the gap equals δⱼ, as follows by subtracting the remaining totals. The next entry of a is qⱼ, and δⱼ = δⱼ₋₁ + qⱼ − X < qⱼ. The last gap is zero.

### Reverse direction, part 1

At any unit gap compare the equal-size prefixes of c and a. Let d, s and e be the differences in their counts of 2s, all Y entries and the special reset, respectively, always taking c minus a. Then |d| ≤ 2, |s| ≤ n and |e| ≤ 1. Subtract X per position. A 2 contributes 2 − X = −Db − 10n. Each Y entry contributes a multiple of D plus 3, with the additional correction 1 − 3n on the special reset. For an integer u we get

1 = Du − 10nd + 3(s − ne) + e.

**First**, |Du| ≤ 26n + 2 < D, so u = 0. **Second**, |10nd| ≤ 6n + 2 < 10n, so d = 0. **Third**, reduction modulo 3 gives e = 1, forcing s = n.

**CONSEQUENCE AT EVERY UNIT GAP**  The c prefix has used all n entries of Y and the a prefix has used none. Both have used the same number of 2s. If each has t copies of 2, the c prefix gives j ≥ n + t. The a prefix gives j ≤ n + t since it has only X and 2 entries. Hence j − t = n. All X entries of a have appeared and none of c.

### A numerical check

For (4,4,5,5,6,6) and b = 15, X = 3,682. Order the signed steps as two copies of (4,5,6,−15). The successive excesses for ε = 1 are

963,     2,166,     3,609,     12,     975,     2,178,     3,621,     1.

After the first reset the signed sum is zero, yet the gap is still 12. A 2 cannot be the next wall on side a. The unit gap arrives only after the second complete triple and its reset.

## Both possible starts give triples

Choose the first 2 after position one in a. It exists because a has two 2s. If its position is j + 1, strict interlacing gives 0 < Cⱼ − Aⱼ < 2. Integrality forces a gap of one. By page 3, j = n if a starts with X and j = n + 1 if it starts with 2. The prefix contains only X and possibly an initial 2.

A 2 at any position h ≤ j of c forces Cₕ − Aₕ = 1 as well. Indeed, Cₕ₋₁ < Aₕ < Cₕ = Cₕ₋₁ + 2, with C₀ = 0. Hence the n entries of Y must already precede that 2. The first n entries of c are exactly Y in some order Q.

### Recover an order that stays in range

**Case 1. The first a entry is X.** For every 1 ≤ i < n, interlacing gives 0 < δᵢ < X. Page 2 recovers the triples.

**Case 2. The first a entry is 2.** Now Aᵢ = 2 + (i − 1)X, so 2 − X < δᵢ < 2 for 1 ≤ i < n. Reverse Q. Its new excess through i equals 1 − δₙ₋ᵢ and is strictly between −1 and X − 1. Being integral, it lies in [0,X − 2]. Zero is allowed in the decoding step on page 2, including when the unreversed excess equals one.

### Why the complexity is strong

For a valid input, k = 8m + 2 and the total unary length is 2nX + 5, up to separators. This is O(m²(b + 1)). The map writes polynomially many marks in unary and uses only polynomial-time integer operations. Malformed source inputs can be sent to the fixed NO list (2,2). Two index permutations are polynomial certificates, checked by summing prefixes. Strong NP-completeness follows from [4]. Requiring the particular mirror form on page 6 also gives a strongly NP-complete decision problem by the same reduction.

### Connection to wall reversals

As in [1], floors lie in (0,1), differ on every indexed wall, and have equal weighted totals across the preparations. Strict leads are read over a full sweep, ignoring zeros. Alternating leads force strictly increasing active lengths by the supporting-line inequalities. Full attainment therefore uses every proper prefix in alternating order.

Conversely, activate the two orders by turns. For the first lead wait one divided by the slope difference in magnitude. For later leads wait two divided by that magnitude. The difference reaches alternating values +1 and −1. Finish the trailing order, wait until equality, then finish the other. A positive common rescaling after a positive start places all activations inside (0,1). Equal final lines give balance. Page 12 proves this criterion and treats a common supply sweep.

### What remains attainable when the last reversal fails

Write the remaining k − 2 walls as a list V of entries above 2. In (2,2,V) and (2,V,2), select the first shared prefix once, labeling it c. After removing this first 2, the prefixes of (2,V) and (V,2) alternate strictly because every entry of V exceeds 2. This gives 1 + 2(k − 2) leads, hence 2k − 4 reversals by the activation construction. Therefore Theorem 1 decides the jump between two consecutive values of the maximum.

## One order with positive alternating sums

Rempe [2] gives a multiset of positive integers in unary. Choose any one order w of its N entries. Start with r₀ = 0 and require

rᵢ = wᵢ − rᵢ₋₁,          rᵢ > 0 for 1 ≤ i < N,          r(N) = 0.

**EARLIER RESULT    /    12 DECEMBER 2026**  He [3, Theorem 1] proves strong NP-completeness for this unrestricted problem. Two 1s occupy the ends. A special anchor forces the events onto one parity. Our alternative below uses a special reset. Every entry exceeds 4.

### An alternative reduction

Output P together with Y(0) from page 2. No parity assignment is part of the input. At the end of any successful order, the two position classes each have n entries and sum nX, because the final residual is the even total minus the odd total.

For one class let s count entries from Y(0), and let e be 1 if the special reset occurs there and 0 otherwise. After subtracting nX, the class sum satisfies

0 = Du + 3(s − ne),          |3(s − ne)| ≤ 3n < D.

Consequently s = ne. One class is exactly P and the other is exactly Y(0). If necessary reverse the full order so P occupies the odd positions. Reversal preserves feasibility because wᵢ = rᵢ₋₁ + rᵢ with both endpoint residuals zero. Let δ denote the excesses for the resulting order of Y(0).

r(2i − 1) = X − δᵢ₋₁,            r(2i) = δᵢ.

All proper residuals are positive exactly when 0 < δᵢ < X for 1 ≤ i < n. Also δₙ = 0. Page 2 gives the equivalence with the source problem in both directions. The output has 8m entries with total 2nX, and a verifier just reads one permutation.

### Where doubling changes the question

He [3, p. 2] uses E = 4m and K = 4E + 5. Ordinary anchors equal C. Resets and endpoints are smaller, and every positive event C + Kx + 1 exceeds C + E. Thus the special anchor C + E occurs exactly once and the output is never a doubled list.

Two copies contain four 1s. Only two can occupy endpoints, and each interior entry is the sum of two positive integers. Thus simply doubling this construction always fails. Page 11 gives the scaled version. Theorem 4 uses a different construction. Page 7 separates the free order from the demand that each parity class reproduce L.

## Can every solution be mirrored?

Call a witness mirrored if it has the form below, where P and Q have the same positive length and P, Q and Z together partition the indexed entries of L. The middle Z may be empty.

a = (P, Z, reverse Q),             c = (Q, Z, reverse P).

Suppose the two heads strictly interlace through their last sums, with final gap g > 0. If every z in Z exceeds g, the construction works. In the middle each common increment preserves g. In the reversed tail the earlier gaps recur and the strict inequalities follow from the original head inequalities. This sufficient condition is formalized in CommonMiddle.lean.

### A list that forces a different witness

L = (2, 2, 32, 32, 64, 64, 64, 72, 80, 129).

| Position | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Order a | 64 | 72 | 64 | 64 | 2 | 2 | 32 | 80 | 32 | 129 |
| Order c | 129 | 32 | 72 | 32 | 2 | 2 | 64 | 64 | 80 | 64 |
| Gap Cⱼ − Aⱼ | 65 | 25 | 33 | 1 | 1 | 1 | 33 | 17 | 65 | 0 |

Each proper gap lies strictly between zero and the next entry of a. For a mirrored witness some gap of one must occur during the heads or at their end. A 2 in Z forces the entering gap to be one. A 2 in Q forces the gap just after it to be one. Otherwise both 2s lie in P and the second forces a unit gap just before it.

### Why no disjoint heads can reach that gap

At such a gap let d, e, v, w be the signed counts in the Q prefix minus the P prefix of 2, 129, 72 and 80 respectively. Modulo 8, 2d + e agrees with 1. Since |2d + e − 1| ≤ 6, equality holds, so e = ±1. Subtracting the contribution of 2 and 129 leaves a multiple of 32. Thus v + 2w is zero modulo 4. Both counts lie in {−1,0,1}, giving v = w = 0.

The 72 and 80 occur once each, so disjointness excludes both from the prefixes. The 129 must occur. All remaining entries of these prefixes are at most 64.

**Before 129**, every new gap equals the Q entry minus a strictly positive remainder, so it is below 64. A 129 on the P side therefore fails. On the Q side it creates a gap of at least 65, which can neither finish at one nor precede another P entry of at most 64.

**WHY THE −3n TERM MATTERS**  Removing −3n from the special reset produced false positives in all 11 negative controls. For every m ≥ 2, this change gives H + 3 and H + 4. These singleton heads reach gap one, and every remaining entry exceeds one. Thus every modified wall list succeeds. Lean checks this in Unary.noShiftAlways.

## Doubling can change the answer

Interlacing L always gives a valid order of two copies of L. Just weave the two permutations together, beginning with the one whose first prefix is smaller. The converse fails even with exactly two 2s in L.

**THEOREM 2    /    A 26-WALL SEPARATION**  For the list L below there is a successful alternating order of L + L, yet no two permutations of L strictly interlace. The Lean theorem Unary.Separation.separates checks the exact statement, including both answers.

### Why the walls fail

Items = (13, 14, 15, 16, 17, 17, 19, 19, 23),          b = 51.

The items satisfy the size and sum promises. A triple through 14 needs two other entries summing to 37. None exist. In particular, 14 + 23 would require a second 14. Hence this source is NO. With n = 12, D = 360 and X = 18,482, Theorem 1 gives a NO wall instance. It consists of twelve copies of 18,482 followed by

23,165,  23,525,  23,885,  24,245,  24,605,  24,605,  25,325,  25,325,  26,765,  125,  125,  90,  2,  2.

### How the doubled order succeeds

Two copies of the items admit six triples of sum 51. Each row below contains three triples. Across both rows each original item occurs exactly twice, counting repetitions.

| Row | First triple | Second triple | Third triple |
| --- | --- | --- | --- |
| 1 | 13 + 15 + 23 | 13 + 19 + 19 | 14 + 14 + 23 |
| 2 | 15 + 17 + 19 | 16 + 16 + 19 | 17 + 17 + 17 |

Encode each row as Q₁ or Q₂ using page 2 with ε = 1. Append a reset after each triple, making the final reset of each row special. Let P be twelve copies of X. Weave the following two lists, starting with the first.

(P, 2, 2, reverse Q₂)          and          (Q₁, 2, 2, P).

Each row ends at excess one. The head uses the first row and the reversed tail uses the second, so page 3 gives all inequalities. Together they use two copies of L. Neither position class is required to equal L. The file Separation.lean checks the explicit 52-entry witness directly and derives impossibility for the walls from the single 14.

This refutes the universal converse. A hardness proof for the free doubled problem needs its own reverse implication.

## Recovering two sets of exact fills

**WHY THE TWO ROWS MATTER**  Doubling L permits each position class to take a different share of its entries. A successful order still determines two rows of the same length. In Witness852.csv the two rows have 53 and 51 groups, hence 52 and 50 ordinary resets. Each row has one reserved reset.

Take positive integer items of size at most B and total sB, with B and s positive integers. Add s resets −B for n ≥ 4 steps. Reserve one reset. Call the other n − 1 steps the signed core K. Use page 2 with b = B and ε = 1. Write L = (P,Y(1),2,2), k = 2n + 2 and T = sum(L).

### Theorem 3. Exact criterion for this encoding

**Two copies of L admit a free order if and only if two copies of K can be arranged in two equal-length rows with all running sums in [0,B].** Each row ends at B, since their sums total 2B. Appending one reserved reset per row returns both to zero. The rows may use different items and reset counts.

### Why a successful order gives two rows

Select k entries of sum T + t, with t = 0 or 1. Relative to L, write d, v, e for the changes in counts of 2s, Y entries and special resets. Then |d| ≤ 2, |v| ≤ n and |e| ≤ 1. As on page 3, for an integer u we have

t = Du − 10nd + 3(v − ne) + e.

The same bounds give u = d = 0. Modulo 3 gives e = t, then v = nt. These are the only possible counts.

| Selected sum | Copies of 2 | Copies of X | Y entries | Special resets |
| --- | --- | --- | --- | --- |
| T | 2 | n | n | 1 |
| T + 1 | 2 | 0 | 2n | 2 |

Unweave the order into odd entries a and even entries c. Both sum to T. A noninitial 2 in a forces a unit gap. At any such gap, the c prefix and the remaining a suffix sum to T + 1. Thus the c prefix contains all its Y entries, the a prefix contains all its X entries, and their counts of 2s agree.

As on page 4, the first n entries of c are its Y entries. They total nX + 1 and include one special reset. Subtracting nX gives 1 = Dpₙ + 1, so the signed total is zero. Removing the special reset leaves a core of sum B. It defines its own Data with the same n, B, D, H and X. Apply the decoder in the orientation from page 4. Reversing the entire order gives the other row. Injectivity of the ordinary tags recovers every signed multiplicity across the two rows.

### Why two rows suffice

Each packed row gives a valid prefix ending at gap one. Traverse the first prefix, play all four 2s at that gap and traverse the other prefix backwards. The residual stays positive until the final zero. Together the prefixes and four 2s use exactly two copies of L.

Lean 4.19.0 checks both directions in Unary.Data.doubledSignedRows.

## Forcing one copy of each item

**THEOREM 4    /    DOUBLED LISTS IN UNARY**  Deciding whether the recurrence on page 5 admits a successful order is strongly NP-complete even when every multiplicity is even, exactly four entries are 2 and all others exceed 4.

Append one reset to each row in Theorem 3. Every reset takes the sum from B to zero. Splitting there gives 2s groups of sum B covering both copies of the items.

### Make the number of source triples even

If m is odd, multiply the original items and target by 30. For the old target b choose h = 1 − (b mod 3) and add the triple (10b + h, 10b + h, 10b − 2h). The new entries are 1 modulo 3, so each triple uses either all three or none. They sum to 30b and satisfy the strict size bounds since b ≥ 3. Write m₀, b₀ for the original parameters. Hereafter m, b denote the padded values, with m even.

### Build five entries per index

Append m zeros as labels to the 3m items to obtain z₁,…,zᵣ with r = 4m. For 1 ≤ i ≤ r define

Fᵢ = 10r³ + 4r²i + i²,       J = 100(b + 1),       M = 100JFᵣ,       B = 16M + 8b.

A contains all five entries at each index, retaining repeats. Paper index i is Lean index i − 1.

| Name | Value | Coefficient of M | Coefficient of J |
| --- | --- | --- | --- |
| Uᵢ | 4M + 8zᵢ | 4 | 0 |
| Cᵢ⁺ | 6M + 4(b − zᵢ) + 2JFᵢ | 6 | +2Fᵢ |
| Cᵢ⁻ | 6M + 4(b − zᵢ) − 2JFᵢ | 6 | −2Fᵢ |
| Vᵢ⁺ | 5M + 2(b + zᵢ) − JFᵢ | 5 | −Fᵢ |
| Vᵢ⁻ | 5M + 2(b + zᵢ) + JFᵢ | 5 | +Fᵢ |

In particular, 2Vᵢ⁺ + Cᵢ⁺ = 2Vᵢ⁻ + Cᵢ⁻ = Uᵢ + Cᵢ⁺ + Cᵢ⁻ = B. Also ΣUᵢ = mB. The five values per index total (3B + Uᵢ)/2, so A has 20m entries of total sB with s = 13m/2.

### Classify every group of sum B in two copies of A

Each entry is within 3JFᵣ = 0.03M of its leading multiple of M. Thus every group has three or four entries. Including the target correction 8b, the total error from replacing all entries by their leading multiples is less than M. Hence the leading coefficients must sum to 16. The only patterns are

4 + 4 + 4 + 4,                  4 + 6 + 6,                  5 + 5 + 6.

After removing these multiples of M, the total contribution independent of J, including −8b, has magnitude at most 40b < J. Therefore the coefficients of J must sum to zero as well. This separates the index conditions from the original item values.

## Why the auxiliary groups are forced

**Pattern 4 + 6 + 6.** The two C terms must have opposite signs and the same index i since the Fᵢ are positive and strictly increasing. The remaining entry must be a U of the value Uᵢ. Equal source values are interchangeable.

**Pattern 5 + 5 + 6.** The two V coefficients must have the same sign. A difference of F values has magnitude below 5r³, while every 2Fᵢ exceeds 20r³. We therefore need Fⱼ + Fₖ = 2Fᵢ. Expanding gives

4r²(j + k − 2i) = 2i² − j² − k².

The right side has magnitude less than 4r², giving j + k = 2i and j² + k² = 2i². Hence j = k = i. The group is precisely two copies of Vᵢ of one sign with the corresponding Cᵢ of that sign.

**Pattern 4 + 4 + 4 + 4.** These four U labels sum to b. Two positive labels cannot reach b and four exceed it. Each group gives one zero and a valid source triple.

### Recover the exact multiplicity of every source value

Fix a positive label x. Assign weight 4 to each U with label x, −2 to each C with label x and 1 to each V with label x. Give all other entries weight zero. The triple patterns contribute 4 − 2 − 2 = 0 or 1 + 1 − 2 = 0 when their common label is x, and zero otherwise. Each index with label x supplies 4 − 2 − 2 + 1 + 1 = 2 in A and hence 4 in two copies of A.

Only quadruples contribute, with weight 4 per occurrence of x in a recovered triple. Thus we recover exactly the 3m source items, including repetitions, in m legal triples. If numerical entries coincide, match occurrences to their original labels in any consistent way before counting.

### Construct a successful doubled order

At each index use two V groups and the C pair with one U. Group the remaining U entries by source triples, each with a zero. Split the 12m triples and m quadruples evenly by type. Each row has 20m items and s = 13m/2 groups. With a reset per group the two lengths equal n = 53m/2. Remove the final reset from each row to obtain the two rows required by Theorem 3.

### Cost in the original input parameters

With m, b after padding, the output has 106m + 4 entries and 4nX + 10 marks. We have m ≤ m₀ + 1 and b ≤ 30b₀. As B = O(m³(b + 1)) and X = 30nB + 10n + 2, the total length including separators is O(m₀⁵(b₀ + 1)). Each entry is at most 2X = O(m₀⁴(b₀ + 1)). A valid unary source has at least m₀b₀ marks. Computing the integers and writing the output therefore take polynomial time.

Test the source conditions on page 2 first. A failed parse, nonpositive parameter, wrong list length or total, or an item violating a strict bound gives four 2s. The second residual is zero too early. Page 11 gives the precise verification argument and Lean statements.

## Which statements does Lean check?

### Valid inputs

Unary.Instance holds items of type List Int, b of type Int and m of type Nat, together with proofs of five conditions. Both b and m are positive, the list length is 3m, its sum is mb, and each x satisfies b < 4x and 2x < b. These m and b are the original parameters m₀ and b₀ of pages 9–10.

    Unary.Instance.strongDoubled (u : Unary.Instance) :
      Unary.threePartition u.items u.b ↔ DoubledOrdering.orderable u.doubledOutput

The left side permits a permutation cut into consecutive triples. The right side permits every permutation of the output. The lemmas doubledShape and doubledSize give even multiplicities, four 2s, bounds on other values, and exact size. The lemma unaryBound bounds the final length and sum using the original input parameters. The two encoders list items in different orders. We compare multisets, including every repeat.

### Invalid inputs

A missing record represents a parse failure. SourceCheck.lean tests a present record against all five conditions. The three equivalences cover every optional record. The lemmas wallShape, freeShape and doubledShape verify the numerical restrictions even on rejected inputs.

| Equivalence in Unary.Source | Question on valid input | Output on rejection |
| --- | --- | --- |
| wallIff | Two orders of one list | (2, 2) |
| freeIff | One unrestricted order | (5, 5, 5, 5) |
| doubledIff | One order of a doubled list | (2, 2, 2, 2) |

### Why scaling two copies of He’s output fails

Suppose every entry is a multiple of a positive integer d. So is every residual. Each interior entry is a sum of two positive residuals and is at least 2d. Only the endpoints can equal d. Thus a list with at least two copies of d fails after doubling. Scaling He’s output by 2 and doubling meets the restrictions of Theorem 4 but always gives NO.

The divisibility assumption matters. In (3, 4, 3, 5, 3) the minimum occurs three times, yet the residuals are 3, 1, 2, 3, 0. The order (2, 4, 2) attains the bound when d = 2. Page 13 gives a family of examples.

### Why the classification is strong

A certificate lists occurrence indices. Mark each index exactly once and test the recurrence or both prefix sums in one pass. Every absolute residual is at most the input sum. Verification takes polynomial time. Unary 3-Partition is NP-hard [4], and our maps have polynomial unary length and construction time. Equivalently, when the source target is polynomial in the group count, each output entry is polynomial in the output count. This gives strong NP-completeness.

Parsing strings, runtime bounds, NP membership and the source hardness theorem remain written or cited. The Lean equivalences begin at the optional record.

## From prefix sums to reversals

This argument supplies the continuous step used on pages 1 and 4. Fix positive lengths Lᵢ with total T. On each wall take αᵢ ≠ βᵢ in (0, 1). Floors on different walls may coincide within one preparation. Require equal held amounts Σ Lᵢαᵢ = Σ Lᵢβᵢ = M₀. At density z compare the two excesses

Eα(z) = Σ Lᵢ max(z − αᵢ, 0),          Eβ(z) = Σ Lᵢ max(z − βᵢ, 0).

Read the signs of Eα − Eβ over [0, 1]. Discard zeros and count changes. A lead means a strict inequality. Let p₁ < … < pₕ be selected nonempty proper prefix sums of two indexed orders, alternately labelled by the order supplying the sum. A shared value may appear once with either label.

### Every switch forces an increase

Sort each order by its floors, breaking ties arbitrarily. At x the terms strictly active in Eα have total length a. Their affine sum is a supporting line at x, since each positive part dominates both zero and its affine argument. This works at corners too. If α leads at x and β leads at y > x with active length c, add the two supporting inequalities to get

0 < Eα(x) − Eβ(x) + Eβ(y) − Eα(y) ≤ (c − a)(y − x).

A leader cannot have active length zero. At full length its excess is Tz − M₀, a lower bound for the other excess. Thus each leader gives a proper prefix. Pick one point in each sign block. The labels alternate and the chosen lengths increase strictly.

### Every such sequence can be realized

Set p₀ = 0 and start at time 1. At step j activate the next walls of the indicated order together until its active length is pⱼ. The other active length is pⱼ₋₁. Wait 1/p₁ at the first step and 2/(pⱼ − pⱼ₋₁) thereafter. The selected side leads by one at each sample. Fully activate the trailing side, wait 1/(T − pₕ) to reach equality, then finish the leader.

The final lines coincide, giving balance. Divide all times by one plus the last activation time. This preserves the signs and puts all floors in (0, 1), with no simultaneous activations across sides. Exactly 2k − 3 switches require all 2k − 2 proper prefixes to alternate. Conversely, in that case every activation adds one wall, and the construction attains the bound.

### A full sweep at matched supply

Add the same continuous strictly increasing inventory h(z) and M₀ to each excess to form supply maps F and G. They agree at both endpoints. At supply s let x = F⁻¹(s), y = G⁻¹(s). Then Eα(y) > Eβ(y) exactly when F(y) > G(y) = s, or x < y. At x the test is equivalent since G(x) < F(x) = s = G(y) exactly when x < y. A common strictly decreasing readout preserves the lead. As s crosses the full range, y covers [0, 1]. Reversing the sweep preserves the count.

## When one wall grows by one unit

The maximum number of reversals can rise and then fall as a single integer length increases. Fix three walls of lengths 2, 2 and 6. Let the fourth grow from 6 to 8.

| Wall list L | Two orders of L | Free order of L + L | Maximum reversals |
| --- | --- | --- | --- |
| (2, 2, 6, 6) | NO | NO | 4 |
| (2, 2, 6, 7) | YES | YES | 5 |
| (2, 2, 6, 8) | NO | NO | 4 |

### The middle case

Take A = (6, 2, 2, 7) and C = (7, 2, 2, 6). Their proper prefixes alternate. Both totals are 17.

A₁ = 6 < C₁ = 7 < A₂ = 8 < C₂ = 9 < A₃ = 10 < C₃ = 11.

Taking entries alternately from A and C gives (6, 7, 2, 2, 2, 2, 7, 6). Its residuals are 6, 1, 1, 1, 1, 1, 6, 0. In the other two lists every length is even, so the four 2s after doubling cannot fit at the endpoints. Interlacing would give a free order by page 7, so it too is impossible. Pages 4 and 12 give the exact maxima.

### A whole interval of gaps

**COROLLARY    /    INTEGER LENGTHS**  Fix a positive integer d. Let a and every entry of Z be positive multiples of d, with at least two copies of d in Z. Set L(g) = (a, a + g, Z). For every integer 0 ≤ g ≤ d, strict interlacing of L(g) and a successful free order of two copies are each possible exactly when 0 < g < d.

**Endpoints.** At g = 0 and g = d, every entry is a multiple of d. At least four entries of the doubled list equal d. The endpoint lemma on page 11 rules out a free order and hence strict interlacing.

**Interior.** Use (a, Z, a + g) and (a + g, Z, a). At each proper step, the second prefix sum exceeds the first by g. Every next entry of the first order exceeds g, so the prefixes strictly interlace. Weaving the orders supplies the free witness.

**Every k ≥ 4.** Append any k − 4 even lengths above 4 to each list in the table. Take d = 2, a = 6 and let Z contain the two 2s and the new lengths. As g runs through 0, 1, 2, page 4 now gives the three maxima 2k − 4, 2k − 3, 2k − 4.

Lean checks both decisions in Unary.closedGapCriterion. The reversal counts also use the written continuous argument. This corollary concerns the stated family. Page 7 separates the decisions in general.

## Verification and prior work

| Result | Verification |
| --- | --- |
| Two permutations and free order | Lean checks the discrete maps. Page 12 proves the continuous link. |
| Mirrored construction | Lean checks sufficiency. Page 6 gives a written counterexample. |
| 26-wall separation | Lean checks the two answers for the same wall list. |
| Doubled lists | Lean checks the two rows, padding, equivalence, shape and size. |
| Rejection and endpoints | Lean checks all three output shapes and the gap criterion on page 13. |

Lean 4.19.0 rebuilt 32 proof modules. The 106 selected axiom reports use only subsets of propext, Classical.choice and Quot.sound. Run python run_review.py --lean with that version on PATH. Build.txt records the exact declarations. Page 11 identifies the written complexity steps.

### Reproduction and scope

For m = 1, 2, 3 the target ranges were 3–30, 3–27 and 3–15. We tested all 284 sorted legal inputs for the doubled construction at packing level and verified 230 positive orders directly. Negative tests stopped at packing. Lean and Python agreed on the output multisets of 289 inputs including those 284, with 76,416 entries in total.

The AI reviews covered earlier drafts. Claude reported matching 93 selected axiom reports across 30 modules of draft 0.5. The corollary on page 13 followed those reviews. This preprint has not undergone independent human peer review.

### What the earlier theorem covers

Zixuan He [3, Theorem 1] proved strong NP-completeness for unrestricted order. Pages 5 and 11 show why that construction does not directly give either restriction here. This comparison alone cannot establish historical priority.

### Sources

[1] Michael S. Moniz, *When the Stronger Pull Switches*, v3.2 (2026). DOI 10.5281/zenodo.25111913.

[[2] Lasse Rempe, Complexity of finding a permutation involving alternating sums, MathOverflow 508213.](https://mathoverflow.net/questions/508213/complexity-of-finding-a-permutation-involving-alternating-sums)

[[3] Zixuan He, Strong NP-completeness of positive-prefix alternating ordering, Zenodo, 12 December 2026.](https://zenodo.org/records/25124372)

Version 1.0, Theorem 1 and construction on p. 2, proof on pp. 3–4 and scope in §4. DOI 10.5281/zenodo.25124372.

[4] M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), §4.2 and problem SP15, 3-Partition.

[[5] A. Newman, H. Röglin and J. Seif, The Alternating Stock Size Problem and the Gasoline Puzzle, Appendix A.](https://arxiv.org/pdf/1511.09259#page=25)

### Contributions and use of AI

Michael S. Moniz posed the wall and complexity questions and directed the research. Neon (Gemini) identified the common-middle obstruction and proposed the mirror test. Claude located [3], tested the converse and supplied examples and Lean controls. ChatGPT developed the reductions, weight argument, additional proofs, code and manuscript, drawing on [5] and the AI reviews.
